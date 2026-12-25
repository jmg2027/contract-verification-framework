#!/bin/sh
set -eu

SRC="$(cd "$(dirname "$0")" && pwd)"
LEAN416="${LEAN_416:-$HOME/.elan/toolchains/leanprover--lean4---v4.16.0/bin/lean}"
LEAN433="${LEAN_433:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}"

# 1. Forbidden token scan (code lines, properly stripping both single-line and multi-line /- ... -/ and -- comments)
strip_comments() {
  awk '
    {
      s = $0; out = ""; i = 1; n = length(s)
      while (i <= n) {
        c2 = substr(s, i, 2)
        if (depth > 0) {
          if (c2 == "/-") { depth++; i += 2 }
          else if (c2 == "-/") { depth--; i += 2 }
          else { i++ }
        } else {
          if (c2 == "/-") { depth++; i += 2 }
          else if (c2 == "--") { break }
          else { out = out substr(s, i, 1); i++ }
        }
      }
      print out
    }
  ' "$1"
}
for f in ReportLiveness.lean MacOSRecovery.lean CostCrossover.lean Audit.lean; do
  if strip_comments "$SRC/$f" | grep -En '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' >/dev/null 2>&1; then
    echo "FAIL: forbidden token found in $f"
    exit 1
  fi
done
echo "[OK] Forbidden token scan: 0 hits (full comment-aware lexer)"

run_version() {
  ver="$1"
  lean_bin="$2"
  tmp="$(mktemp -d "/tmp/nlc-v02-verify-${ver}-XXXXXX")"
  trap 'rm -rf "$tmp"' EXIT

  # 2. Clean build with -DwarningAsError=true
  for m in ReportLiveness MacOSRecovery CostCrossover; do
    LEAN_PATH="$tmp" "$lean_bin" -DwarningAsError=true -o "$tmp/${m}.olean" "$SRC/${m}.lean"
  done

  # 3. Axiom audit: all 18 public theorems must have 0 axioms
  audit_out="$tmp/audit.txt"
  LEAN_PATH="$tmp" "$lean_bin" "$SRC/Audit.lean" > "$audit_out"
  total="$(wc -l < "$audit_out" | tr -d ' ')"
  zero_ax="$(grep -c 'does not depend on any axioms$' "$audit_out" || true)"
  if [ "$total" != "18" ] || [ "$zero_ax" != "18" ]; then
    echo "FAIL ($ver): expected 18/18 zero-axiom theorems, got $zero_ax/$total"
    cat "$audit_out"
    rm -rf "$tmp"
    exit 1
  fi
  echo "[OK] Lean $ver: 3 modules clean (0 warnings), 18/18 public theorems 0 axioms"

  # 4. Negative mutation tests (6 mutations; EVERY ONE must fail Lean compilation)
  # M1: policyRep reports Ok on silent without ackExec
  sed 's/if hasObs \.ackExec h then \.reportOk/if true then .reportOk/' "$SRC/ReportLiveness.lean" > "$tmp/M1.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M1.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M1 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M2: asymmetric_fsync_safe without startedFsync
  sed 's/Reach ⟨false, true, receiptFsync⟩/Reach ⟨false, false, receiptFsync⟩/' "$SRC/MacOSRecovery.lean" > "$tmp/M2.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M2.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M2 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M3: hostSpawn without lockOwner = .host guard
  awk '/\| hostSpawn/{in_hs=1} in_hs && /w\.lockOwner = \.host/{in_hs=0; next} {print}' "$SRC/MacOSRecovery.lean" > "$tmp/M3.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M3.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M3 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M4: macos_bwc_reversal at α = 1/10001 (below crossover!)
  sed 's/robC 100 1 200 0 1 9999 2 < robB 100 10200 0 1 9999 2/robC 100 1 200 0 1 10000 1 < robB 100 10200 0 1 10000 1/' "$SRC/CostCrossover.lean" > "$tmp/M4.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M4.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M4 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M5: receipt_fsync_survives_any_reboot mutated to receiptFsync = false (proves non-degenerate signature!)
  awk '/theorem receipt_fsync_survives_any_reboot/{in_t=1} in_t{gsub(/⟨false, true, true⟩/, "⟨false, true, false⟩")} /^$/{in_t=0} {print}' "$SRC/MacOSRecovery.lean" > "$tmp/M5.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M5.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M5 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M6: no_split_brain_with_receipt_fsync mutated to receiptFsync = false (proves receiptFsync necessity!)
  awk '/theorem no_split_brain_with_receipt_fsync/{in_t=1} in_t{gsub(/⟨false, true, true⟩/, "⟨false, true, false⟩")} /^$/{in_t=0} {print}' "$SRC/MacOSRecovery.lean" > "$tmp/M6.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M6.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M6 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  echo "[OK] Lean $ver: 6/6 negative mutations rejected"
  rm -rf "$tmp"
  trap - EXIT
}

run_version "4.16.0" "$LEAN416"
run_version "4.33.1" "$LEAN433"
echo "ALL CHECKS PASSED (Lean 4.16.0 & 4.33.1)"
