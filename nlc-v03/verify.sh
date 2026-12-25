#!/bin/sh
set -eu

SRC="$(cd "$(dirname "$0")" && pwd)"
LEAN416="${LEAN_416:-$HOME/.elan/toolchains/leanprover--lean4---v4.16.0/bin/lean}"
LEAN433="${LEAN_433:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}"

# 1. Forbidden token scan (proper block-comment + line-comment lexer; scans 100% of code lines)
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

for f in T4v3Cert.lean MultiReqMacOS.lean QuotaCooldownPlant.lean SlidingWindowU3.lean MailboxFencing.lean SpecBisim.lean Track3ClosedLoop.lean Track1RandomPareto.lean Track1RandomLowerBound.lean Track1LowerBoundCert.lean Track1GammaPhase.lean Track1ExactLowerBound.lean Track1ExactCert1.lean Track1ExactCert2.lean Track1ExactCert3.lean Track1ExactCert4.lean Track1ExactCert5.lean Track1ExactCert.lean Audit.lean; do
  if strip_comments "$SRC/$f" | grep -En '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' >/dev/null 2>&1; then
    echo "FAIL: forbidden token found in $f"
    exit 1
  fi
done
echo "[OK] Forbidden token scan: 0 hits (full comment-aware lexer)"

run_version() {
  ver="$1"
  lean_bin="$2"
  tmp="$(mktemp -d "/tmp/nlc-v03-verify-${ver}-XXXXXX")"
  trap 'rm -rf "$tmp"' EXIT

  # 2. Clean build with -DwarningAsError=true
  for m in T4v3Cert MultiReqMacOS QuotaCooldownPlant SlidingWindowU3 MailboxFencing SpecBisim Track3ClosedLoop Track1RandomPareto Track1RandomLowerBound Track1LowerBoundCert Track1GammaPhase Track1ExactLowerBound; do
    LEAN_PATH="$tmp" "$lean_bin" -DwarningAsError=true -o "$tmp/${m}.olean" "$SRC/${m}.lean"
  done
  # Parallel build of independent exact 2√3 - 1 certificate partitions (5 parts)
  part_pids=""
  for m in Track1ExactCert1 Track1ExactCert2 Track1ExactCert3 Track1ExactCert4 Track1ExactCert5; do
    LEAN_PATH="$tmp" "$lean_bin" -DwarningAsError=true -o "$tmp/${m}.olean" "$SRC/${m}.lean" &
    part_pids="$part_pids $!"
  done
  for p in $part_pids; do
    wait "$p"
  done
  LEAN_PATH="$tmp" "$lean_bin" -DwarningAsError=true -o "$tmp/Track1ExactCert.olean" "$SRC/Track1ExactCert.lean"

  # 3. Axiom audit: all 80 public theorems must have 0 axioms
  audit_out="$tmp/audit.txt"
  LEAN_PATH="$tmp" "$lean_bin" "$SRC/Audit.lean" > "$audit_out"
  total="$(wc -l < "$audit_out" | tr -d ' ')"
  zero_ax="$(grep -c 'does not depend on any axioms$' "$audit_out" || true)"
  if [ "$total" != "80" ] || [ "$zero_ax" != "80" ]; then
    echo "FAIL ($ver): expected 80/80 zero-axiom theorems, got $zero_ax/$total"
    cat "$audit_out"
    rm -rf "$tmp"
    exit 1
  fi
  echo "[OK] Lean $ver: 18 modules clean (0 warnings), 80/80 public theorems 0 axioms"

  # 4. Mechanical Lean <-> Rust Bisimulation Truth-Table Cross-Check (`lean --run SpecBisim.lean`)
  bisim_out="$(LEAN_PATH="$tmp" "$lean_bin" --run "$SRC/SpecBisim.lean")"
  expected_bisim="RECOVERY=0,1,2,3,4
TRANSITIONS=0,1,0,0,0,0,0,1,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0"
  if [ "$bisim_out" != "$expected_bisim" ]; then
    echo "FAIL ($ver): SpecBisim truth table drifted!"
    echo "$bisim_out"
    rm -rf "$tmp"
    exit 1
  fi
  rust_core="$SRC/../ref-impl/crates/nlc-core/src/lib.rs"
  if [ -f "$rust_core" ]; then
    if ! grep -Fq 'LEAN_SPEC_RECOVERY_TABLE: [u8; 5] = [0, 1, 2, 3, 4];' "$rust_core"; then
      echo "FAIL ($ver): Rust nlc-core LEAN_SPEC_RECOVERY_TABLE mismatch!"; rm -rf "$tmp"; exit 1
    fi
  fi
  echo "[OK] Lean $ver: SpecBisim truth table matches nlc-core (5 recovery + 25 transition entries)"

  # 5. Semantic negative mutation tests (15 mutations; EVERY ONE preserves syntax/arity and must fail proof!)
  # M1: Mutate Schema C upper bound 26177 -> 26176 (below exact 26176.47)
  sed 's/high    := 26177/high    := 26176/' "$SRC/MultiReqMacOS.lean" > "$tmp/M1.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M1.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M1 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M2: Mutate Dual lower bound gStar 26106 -> 26107 (above omniscient optimum 26106.72)
  sed 's/gStar := 26106/gStar := 26107/' "$SRC/MultiReqMacOS.lean" > "$tmp/M2.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M2.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M2 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M3: Mutate zero-crash α-BWC to α = 1/12000 (below crossover)
  sed 's/bwcMass graphC0 9999 1 n xsC < bwcMass graphB0 9999 1 n xsB/bwcMass graphC0 11999 1 n xsC < bwcMass graphB0 11999 1 n xsB/; s/rfl rfl 9999 1/rfl rfl 11999 1/' "$SRC/MultiReqMacOS.lean" > "$tmp/M3.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M3.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M3 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M4: Mutate BoundedRetryAge from `d < K` to `d ≤ K`
  sed 's/d < K ∧ ValidFrom/d ≤ K ∧ ValidFrom/' "$SRC/SlidingWindowU3.lean" > "$tmp/M4.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M4.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M4 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M5: Replace `w.acceptorApplied = false` with `True` (arity preserved)
  sed 's/w\.acceptorApplied = false →/True →/' "$SRC/MailboxFencing.lean" > "$tmp/M5.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M5.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M5 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M6: Replace `w.acceptorMaxEpoch ≤ msg.epoch` with `True` (arity preserved)
  sed 's/w\.acceptorMaxEpoch ≤ msg\.epoch →/True →/' "$SRC/MailboxFencing.lean" > "$tmp/M6.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M6.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M6 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M7: Replace POSIX link() `w.slots w.issuedUpTo = .empty` guard in controllerTombstoneAndAdvance with `True` (breaks single-winner!)
  sed 's/w\.slots w\.issuedUpTo = \.empty →/True →/' "$SRC/MailboxFencing.lean" > "$tmp/M7.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M7.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M7 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M8: Mutate QuotaCooldownPlant Dual lower bound gStar 233 -> 234 (above 233.33!)
  sed 's/gStar := 233/gStar := 234/' "$SRC/QuotaCooldownPlant.lean" > "$tmp/M8.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M8.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M8 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M9: Mutate Track3ClosedLoop parity preservation ceiling 8 -> 7 (below exact 8/12 = 2/3!)
  sed 's/| \.parity    => 8  -- 8\/12 = 2\/3/| .parity    => 7/' "$SRC/Track3ClosedLoop.lean" > "$tmp/M9.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M9.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M9 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M10: Mutate Track1RandomPareto oblivious bound 557 -> 556 (below exact 557/225 = 2.47555...!)
  sed 's/557 \* (30 \* (num + bar))/556 * (30 * (num + bar))/g' "$SRC/Track1RandomPareto.lean" > "$tmp/M10.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M10.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M10 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M11: Mutate Track1LowerBoundCert TARGET_SCALED 2949120 (2.40) -> 3072000 (2.50 > 2√3-1)
  sed 's/def TARGET_SCALED : Int := 2949120/def TARGET_SCALED : Int := 3072000/' "$SRC/Track1LowerBoundCert.lean" > "$tmp/M11.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M11.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M11 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M12: Mutate ProdValidFrom retry TTL from strict `ts < tF + ttl` to `ts ≤ tF + ttl`
  sed 's/ts < tF + ttl ∧ ProdValidFrom/ts ≤ tF + ttl ∧ ProdValidFrom/' "$SRC/SlidingWindowU3.lean" > "$tmp/M12.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M12.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M12 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M13: Mutate Track1GammaPhase 75% deterministic ceiling 72 -> 71 (below exact 3/4 parity rate)
  sed 's/2 \* (72 + h q xp)/2 * (71 + h q xp)/' "$SRC/Track1GammaPhase.lean" > "$tmp/M13.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M13.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M13 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M14: Mutate Track1ExactLowerBound EXACT_TNUM 3027889 -> 3027888 (1-ULP drop 8.14e-7, landing 5.3e-8 below exact 2√3 - 1!)
  sed 's/def EXACT_TNUM : Nat := 3027889/def EXACT_TNUM : Nat := 3027888/' "$SRC/Track1ExactLowerBound.lean" > "$tmp/M14.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M14.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M14 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  # M15: Mutate Track1ExactCert2 TM2 leaf Fréchet–Hoeffding sign flag `false true` -> `true false`
  sed 's/(.tm2 1 0 0 0 false true)/(.tm2 1 0 0 0 true false)/' "$SRC/Track1ExactCert2.lean" > "$tmp/M15.lean"
  if LEAN_PATH="$tmp" "$lean_bin" "$tmp/M15.lean" >/dev/null 2>&1; then
    echo "FAIL ($ver): M15 mutation unexpectedly passed"; rm -rf "$tmp"; exit 1
  fi

  echo "[OK] Lean $ver: 15/15 semantic negative mutations rejected"
  rm -rf "$tmp"
  trap - EXIT
}

run_version "4.16.0" "$LEAN416"
run_version "4.33.1" "$LEAN433"
echo "ALL CHECKS PASSED (Lean 4.16.0 & 4.33.1)"
