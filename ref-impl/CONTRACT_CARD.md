# Contract Card — `nlc-ref-impl` (`nlc-core` + `nlc-macos-ref`)

`nlc-v02`의 동결된 Lean 4 추상 모델(18개 정리, 공리 0)을 실제 macOS(APFS · 업스트림 번들 SQLite WAL · `flock` · `posix_spawn`) 참조 구현으로 내리는 계약 카드입니다.

## 목표 한 줄 요약
단일 요청 실행에서 `Lock-Before-Read`(`flock` 선획득 후 WAL 조회)와 4상태 영속 장벽(`Unissued → Intent → Started → Terminal | CleanFailed`)을 강제해, 어떤 프로세스 크래시(`SIGKILL`)·동시 경합에서도 **외부 부수효과 최대 1회($C \le 1$)**·**거짓 성공 금지(`NoFalseOk`)**·**원장 분열 금지(`NoSplitBrain`)**를 보장한다.

## 절대 깨지면 안 되는 불변식 (Invariants)

| ID | 코드/계약 용어 | 쉬운 설명 | 기계 검증 대상 |
| :--- | :--- | :--- | :--- |
| **C-LOCK-1** | `LockBeforeRead` (`HostLockProof` 타입상태) | WAL을 읽기 전에 반드시 `flock(LOCK_EX\|LOCK_NB)`을 먼저 잡아야 하며, 락 없이는 복구/스폰 판단 함수 자체를 호출할 수 없다. | Rust 타입 시스템 (`nlc-core`), Kani |
| **C-SAFE-1** | `EffectCount <= 1` (`NoDoubleEffect`) | `Started`가 기록된 뒤 크래시한 요청은 절대 재스폰하지 않고 `Quarantined`로 격리한다. | Kani `kani_recovery_never_retries_started`, `SIGKILL` 결함 주입 테스트 |
| **C-SAFE-2** | `NoFalseOk` & `NoSplitBrain` | `Receipt`(`Terminal`)가 `F_FULLFSYNC`로 내려가기 전에는 성공(`ReportedOk`)을 보고하지 않으며, 성공 보고와 격리가 공존할 수 없다. | Kani `kani_state_machine_safety_and_no_split_brain` |
| **C-WAL-1** | `BundledFullFsyncBarrier` (`WalDurabilityPolicy` + `nlc_strict_fullfsync` VFS) | 자식 장벽 커넥션은 반드시 업스트림 번들 SQLite + 커스텀 `"nlc_strict_fullfsync"` VFS(직접 `F_FULLFSYNC`, 실패 시 `fsync()` 폴백 없이 즉시 `SQLITE_IOERR_FSYNC`) + `journal_mode=WAL` + `synchronous=FULL` + `fullfsync=ON` + `checkpoint_fullfsync=ON`이어야 하며 하나라도 어긋나면 즉시 거부한다. | Kani `kani_durability_policy_fail_closed`, 런타임 PRAGMA 검증 및 VFS 폴백 차단 결함 주입 테스트 |
| **C-FD-1** | `I-G2a~c` FD 위생 + `tree.lock` 고아 손자 감지 + `CleanFailed` 분리 | 호스트는 스폰 직후 락 FD를 즉시 닫고, 락 파일은 `unlink`하지 않으며, 자식은 fd 3(`req.lock`)에 `FD_CLOEXEC`를 설정(`I-G2c`)하고 fd 4(`tree.lock`)는 손자에 상속시켜 래퍼 단독 `SIGKILL` 시 생존 고아 손자를 `OrphanGrandchildRunning`으로 감지한다. `ENOENT`/`EACCES` 등 결정론적 스폰 실패(`G3`)는 `CleanFailed`로 종결한다. | 손자 FD 누수 테스트, 고아 손자 감지 테스트, `ENOENT` `CleanFailed` 테스트 |

## 실패 정책 (Fail-Closed)
- `ReqId` 형식 위반(빈 문자열, 경로 구분자 `/`, `..`, 64바이트 초과) → 즉시 거부(`Err`)하고 파일·DB에 손대지 않는다.
- 자식 장벽 커넥션 PRAGMA 검증 실패(시스템 `libsqlite3` 링크 또는 `fullfsync=0` 등) → 외부 부수효과를 실행하지 않고 즉시 거부한다.
- `Started` 상태에서 락이 비어 있음(자식 사망) → 불확실성($C \in \{0, 1\}$)을 추측하지 않고 `Quarantined`로 닫는다.
- `flock`이 `EWOULDBLOCK` → 이전 자식이 생존 중이므로 재스폰·격리 모두 금지하고 대기/재조회한다.

## 검증 수준
- **`nlc-core`**: **Tier 3** (`rust-gate --strict-audit` + `clippy -D warnings` + `unsafe_code = "forbid"` + 단위/전수 테스트 + **Kani CBMC** 유계 모델 검증 & `kani::cover!` 도달성 확인)
- **`nlc-macos-ref`**: **Tier 1/2 + Live Shell Fault-Injection** (`rust-gate --strict-audit` + `sys.rs`/`strict_vfs.rs` 최소 `unsafe` 격리 및 `// SAFETY:` 주석 + 실제 `SIGKILL`·고아 손자·VFS `F_FULLFSYNC` 폴백 차단·`SQLITE_BUSY` 경합·`ENOENT` 12종 통합 테스트 + APFS 실측 벤치마크)
