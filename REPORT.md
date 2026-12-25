# Contract Verification Framework — 종합 기술 및 리뷰 리포트
*(Standalone Zero-Context Review Package · v1.7 Public Edition · 2026-12-26)*

> **이 문서의 목적**: 이전 배경 맥락이 전혀 없는 **제3자 리뷰어(형식 검증·OS/분산 시스템·Rust·하드웨어 검증 전문가)**가 이 단일 문서와 저장소 소스만으로 원래 문제의식부터 형식 증명(`RollingMemory_v2` · `nlc-v02` · `nlc-v03`), Rust/Kani 참조 구현 및 macOS APFS 실측(`ref-impl`), 실운영 시스템 감사 사례까지의 전 과정을 비판적으로 검토하고 재현할 수 있도록 작성한 공개 정본입니다.
>
> **작성 원칙**: 기계적으로 증명·실측된 사실과 미증명 가정·잔여 신뢰 경계(TCB)를 엄격히 분리하며, 리뷰어가 바로 공격해 볼 수 있는 **자가 식별 취약 지점(Attack Surface)**을 투명하게 공개합니다.

---

## 0. 30초 요약 (Executive Summary)

### 왜 시작했는가?
AI 코딩 에이전트가 대부분의 코드를 작성하는 로컬 데몬(macOS 프로세스 생성·회수, SQLite 원장, 리소스 락)과 비동기 원격 워커를 1인 오너가 운영할 때, 단위 테스트·엄격한 린트·개별 함수 Kani 검증을 통과한 코드에서도 **프로세스 크래시 재개 중복 실행, 거짓 성공 보고, 유한 검증 공허 통과, OS/라이브러리 스펙 괴리** 같은 구조적 결함이 반복적으로 발견됐다.

### 무엇을 만들었는가? (4계층 양방향 폐루프)

```mermaid
flowchart TD
    L0["Layer 0 · 원형 이론 (RollingMemory_v2)\n제한 기억 제어기 · T4.certify · NL2Contract v0.1\nLean 4 공개 정리 386개 · 공리 0"]
    L1["Layer 1 · G-first 단일 요청 OS 복구 (nlc-v02)\nmacOS 공식 계약 연역 · U4 보고 진행성 · Lock-Before-Read\n비대칭 F_FULLFSYNC · Split-Brain 금지 · 전칭 복구\nLean 4 공개 정리 18개 · 공리 0 · 오류 주입 6/6"]
    L2["Layer 2 · Rust/Kani 참조 구현 & macOS APFS 실측 (ref-impl)\nnlc-core (Kani 6/6 · cover 21/21 · SpecBisim) + nlc-macos-ref\n번들 SQLite 3.54.1 · strict_vfs(폴백 0) · tree.lock · 12종 결함 주입 15/15\n실측 APFS c_fsync/c_cache ≈ 41~66배 · 물리 경계 8종 봉인"]
    L3["Layer 3 · 다중 요청·닫힌 루프·확률 정확 하한(2√3-1)·γ 상전이 통합 이론 (nlc-v03)\nT4v3 (ε-slack + Dual + α-BWC) · SpecBisim · Track 3 닫힌 루프 · Track 1 정확 무리수 하한 2√3-1 ≤ W* ≤ 557/225 & γ 상전이\nAPFS(갭 ≤ 71 µs) & 쿼터(1비트 28% 절감) · U3 실전 원장(TTL+EBUSY) · POSIX link() · 2차 Taylor Model + ℤ[√3] 국소 대수\nLean 4 공개 정리 80개 · 공리 0 · 의미론적 오류 주입 15/15"]
    L4["Layer 4 · 실전 운영 코드 감사 사례 (익명화)\n로컬 Rust 데몬 8건 (Critical 3) + 파일 기반 비동기 워커 4건 (Critical 2)\n실운영 아카이브 영수증 덮어쓰기 사고 흔적 포착"]

    L0 --> L1
    L1 -->|"추상 전이 → Rust 코어 + macOS 셸 정제"| L2
    L2 -->|"실측 APFS 지연 & 물리 경계 피드백"| L3
    L1 -.->|"계약 기준 적용"| L4
    L2 -.->|"물리 규약 6종 적용"| L4
    L3 -.->|"G_mailbox / U3 적용"| L4
```

### 정량 검증 현황 (`aarch64-apple-darwin`, macOS)

| 계층 | 디렉토리 | 규모 | 기계 검증 도구 & 결과 | 비고 |
| :--- | :--- | :---: | :--- | :--- |
| **Layer 0** | [RollingMemory_v2/](RollingMemory_v2/) | 70 Lean 모듈 | Lean 4.16.0 & 4.33.1 **386/386 공리 0**, 오류 주입 12/12 | 원형 이론 정본 |
| **Layer 1** | [nlc-v02/](nlc-v02/) | 2,373줄 (3 Lean 모듈) | Lean 4.16.0 & 4.33.1 **18/18 공리 0**, 오류 주입 6/6 | 외부 리뷰 4대 지적 반영 후 동결 |
| **Layer 2** | [ref-impl/](ref-impl/) | ~3,450줄 (2 Rust 크레이트) | `clippy -D warnings` 0, 정적 감사 0건, **Kani 6/6 (21/21 cover, Lean↔Rust 전수 동치 포함)**, 12종 결함 주입 15/15 병렬 스트레스(180/180) PASS | 커스텀 `"nlc_strict_fullfsync"` VFS(폴백 차단) + `tree.lock` 고아 손자 감지기 + `Drop` 전용 close + 부모 디렉터리 `F_FULLFSYNC` |
| **Layer 3** | [nlc-v03/](nlc-v03/) | 18 Lean 모듈 | Lean 4.16.0 & 4.33.1 **80/80 공리 0**, `SpecBisim` 교차 검증 PASS, 의미론적 오류 주입 15/15 | **`Track1ExactLowerBound`/`Cert1..5`/`Cert` (정확 무리수 $W_{\text{obliv}}^* \ge 2\sqrt{3}-1$ 0공리 완전 증명)** + `Track1GammaPhase` + `SlidingWindowU3` `ProdLedger` + `Track1RandomLowerBound`/`Cert` + `Track1RandomPareto` + `Track3ClosedLoop` + POSIX `link()` 묘비 |
| **Layer 4** | 본 리포트 §6 | 익명화 사례 연구 | 로컬 Rust 데몬 **8건(Critical 3)** + 파일박스 비동기 워커 **4건(Critical 2)** 확인 | `otool -L` 바이너리 검사 및 디스크 포렌식 증거 기반 |

### 0.5 기호·약어 정의 박스 (Zero-Context 독해용)

| 기호 / 약어 | 의미 |
| :--- | :--- |
| **$C$ (`effectCount`)** | 단일 논리 요청(`req_id`)에 대해 외부 세계(디스크·API·Git 등)에 실제로 적용된 누적 부수효과 횟수. 목표: $C \le 1$. |
| **`EA1~EA4` / `EA6`** | 환경 공리([ReportLiveness.lean](nlc-v02/ReportLiveness.lean) 정확 정의): **`ea1`**(실패 통지 이전 원본 미실행, $k \le t$), **`ea2`**(원본 실행 또는 실패 통지 도달), **`ea3`**(실패 통지 시점 이후 원본 미실행 펜싱, $t < k$), **`ea4`**(원본 실패 후 1회 재시도 실행 성공), **`ea6`**(양성 실행 완료 통지/영수증 도달). |
| **`U1` / `U3` / `U4` / `C9`** | 사용자 계약 축: `U1`(중복 금지 기준: 누적 $C \le 1$ vs 동시 생존 $\mathrm{Alive} \le 1$), `U3`(중복 방지 키 보존 창 크기 $K$), `U4`(호출자 성공 보고 진행성 `Live_rep`), `C9`(거짓 성공 금지 `NoFalseOk`: $C=0$이면 성공 보고 금지). |
| **`D1` / `D2`** | 장애 도메인: **`D1` (`ProcessCrash`)** — 데몬/자식 프로세스만 사망(커널 버퍼 캐시·`flock` 생존), **`D2` (`OSReboot`)** — 전원 차단·커널 패닉(휘발성 캐시·`flock`·`/tmp` 전원 소멸). |
| **$\mathrm{BWC}_\alpha$** | $\alpha$-오염 혼합 비용: $(1-\alpha)\cdot \text{명목 평균}(E) + \alpha\cdot \text{최악 장기 평균}(W)$. |
| **TCB** | Trusted Computing Base — 형식 증명이 증명하지 않고 전제로 신뢰하는 최하위 경계(OS 커널·컴파일러·스토리지 컨트롤러 등). |

---

## 1. 방법론 전환: 왜 "실패 모드 열거" 대신 "$\mathcal{G}$-first 계약 연역"인가?

초기에는 "발생할 수 있는 장애(크래시, 중복, 타임아웃 등)를 관측으로 하나씩 열거해 패치"하는 방식을 검토했으나, 이 방식은 **열거하지 않은 실패 모드가 항상 남는 열린 목록 문제**가 있다. 이를 해결하기 위해 방법론을 다음 3단계로 뒤집었다:

1. **신뢰 경계(TCB)를 공식 인터페이스 사양(1~2단계)으로 고정**:
   - **1단계(국제 표준)**: POSIX.1-2008/2017 등 OS 이식 표준.
   - **2단계(벤더 공식 계약)**: Apple macOS `man 2`/`man 3` 및 업스트림 SQLite 공식 문서(구현 세부 사항에 불과한 3단계 내부 API는 TCB에 함부로 올리지 않음).
2. **약속된 성질 집합 $\mathcal{G}$만 공리로 채택하고, 약속되지 않은 모든 것은 적대적 비결정으로 둔다**:
   - 예: macOS 공식 문서는 "프로세스가 `D-state`로 멈추지 않는다"거나 "호스트 크래시 후 재기동해도 `waitpid`가 자식을 회수한다"고 약속하지 않는다 → 모델에서 이를 적대적 가능성으로 그대로 열어 둔다.
3. **$\mathcal{G}$로부터 필요·충분 아키텍처를 연역하고, 실측·결함 주입은 $\mathcal{G}$ 반증 도구로 사용한다**:
   - 실측에서 OS/라이브러리가 $\mathcal{G}$의 약속을 어기면(예: Apple `/usr/lib/libsqlite3.dylib`가 `F_FULLFSYNC`를 `F_BARRIERFSYNC`로 치환), 그 즉시 공리 전제를 수정하거나 우회 불가 구현 규약(`rusqlite bundled`)으로 승격한다.

---

## 2. Layer 0: 원형 이론 ([RollingMemory_v2/](RollingMemory_v2/), 386개 정리 · 공리 0)

> 상세 정본: [RollingMemory_v2/RollingMemory_v2.md](RollingMemory_v2/RollingMemory_v2.md)

- **제한 기억 파레토 경계 (Track 1)**: 결정론적 Moore형 2비트 제어기의 최적 평균 비용 `7/3`과 파레토 경계 `(7/3, 5) · (8/3, 4) · (3, 3)` 증명. 출력 타이밍을 Mealy형(현재 입력 동시 사용)으로 바꾸면 1비트로 비용 `1` 달성.
- **압축기 공유 불가성 (Track 2)**: 명목 평균 최적 압축기와 최악 강건성 최적 압축기는 공유 불가능한 반례 존재(공유 최소 코드 3개).
- **쓰기-보존 한계 (Track 3)**: 1스텝 적중률 합 $\le 3/2$ 일반 부등식.
- **범용 정책 검증기 `T4.certify` (Track 4)**: 외부 탐색기가 제안한 정책·잠재함수 증명서를 탐색 과정 신뢰 없이 무한 지평에서 인증(4비트 후보 실증: 명목 약 `2.04947`, 최악 `5.25`, 단 정밀 유리수 해법으로 정수 배율이 `7,441,178,645,760` 13자리까지 팽창).
- **계약 커널 `NL2Contract v0.1`**: `EA1~EA4`만으로 양성 실행 통지(`EA6`) 없이 "중복 금지($C \le 1$) + 효과 진행성(`Live_eff`)"이 실현 가능함을 증명.

### Layer 0에서 Layer 1~3으로 넘어갈 때 닫아야 했던 4가지 공백
1. **보고 진행성(`U4`) 누락**: v0.1은 효과 발생(`Live_eff`)만 요구하고 호출자 성공 보고(`Live_rep`)를 빼서 `EA6` 없이도 통과했다.
2. **추상 환경 공리와 실제 macOS/SQLite의 괴리**: `F_FULLFSYNC` 치환, `flock` 호출측 불변식, `launchd` PID 1 입양에 의한 `waitpid` 무력화, `D1`/`D2` 미분리.
3. **`T4.certify`의 13자리 분모 폭발 & 전역 하한 부재**: 단일 정책 평가만 가능했고 전체 정책 대비 최적성 갭(Primal–Dual)과 $\alpha$-BWC 혼합 비교는 Lean 밖에 있었다.
4. **다중 요청 보존 기간(`U3`)과 네트워크 비동기 워커(`G_mailbox`) 미정식화**.

---

## 3. Layer 1: macOS 계약 연역 & `nlc-v02` ([nlc-v02/](nlc-v02/), 18개 정리 · 공리 0)

### 3.1 정교화된 $\mathcal{G}_{\text{macOS}}$ 공리 카탈로그

| 축 | 확정된 공리 & 출처 계층 | 핵심 스펙 경계 (함정 제거) |
| :--- | :--- | :--- |
| **장애 도메인 이원화** | **`D1` (`ProcessCrash`) vs `D2` (`OSReboot`)** | `D1`은 커널 버퍼 캐시·`flock` 생존; `D2`는 휘발성 캐시·`flock`·`/tmp` 소멸. 두 장애의 영속 비용을 분리. |
| **`G1-proc` / `G1-boot`** | **업스트림 정적 번들 SQLite WAL** `[SQLite-Upstream + Apple-man2]` | macOS 시스템 `/usr/lib/libsqlite3.dylib`는 `F_FULLFSYNC`를 `F_BARRIERFSYNC`로 치환하고, 업스트림조차 `fullfsync=OFF`가 기본값. `D2` 방어에는 **번들 업스트림 SQLite + `synchronous=FULL` + `fullfsync=ON` + `checkpoint_fullfsync=ON`** 필수. |
| **`G2 + I-G2a~c`** | **`flock(LOCK_EX\|LOCK_NB)` 배타 + 자식 상속** `[BSD/Apple-man2]` | 락 주체는 프로세스가 아니라 열린 파일 기술(Open File Description). **`I-G2a`(매 시도 신규 `open`, 스폰 직후 호스트 FD 즉시 `close`) · `I-G2b`(락 파일 `unlink` 절대 금지) · `I-G2c`(자식 진입 직후 `FD_CLOEXEC` 재설정으로 손자 누수 차단)** 3대 호출측 불변식 필수. |
| **`G3`** | **`posix_spawn` 에러 시 미생성 (`CleanReject`)** `[Apple-XNU]` | POSIX.1은 `fork+exec` 폴백을 허용하므로 1단계 공리가 아님. macOS XNU 단일 시스콜(`kern_exec.c`)에 근거하되 `/bin/sh` 폴백이 있는 `posix_spawnp` 배제 및 유효 `&pid` 전달 조건 하에서만 성립. |
| **`G4` 역할 축소** | **비크래시 정상 수명주기 `waitpid` 전용** | 크래시 재기동 시 생존 자식은 `launchd`(PID 1)로 입양되어 `waitpid`가 `ECHILD`로 실패하고 `(pid, start_time)` 벽시계는 역행 가능 → **크래시 복구에서 `G4` 완전 제거**, `G2`(`flock` 생존 프로브) + `G1`(자식 영속 표식)만으로 전이표를 닫음. |

### 3.2 `nlc-v02`의 3대 핵심 정리군 (18개 공개 정리 · 0공리 · 양 Lean 버전)

1. **`U4`(거짓 없는 보고 진행성) 비대칭 붕괴 — [ReportLiveness.lean](nlc-v02/ReportLiveness.lean) (4개 정리)**:
   - `v01_realizable_without_ea6`: `Live_eff` 단독이면 양성 통지(`EA6`) 없이 실현 가능.
   - `u4_impossible_without_ea6`: `NoFalseOk` + `Live_rep`(`U4`)를 넣는 순간 `EA1~EA4`만으로는 **임의의 결정론적 이력 정책**으로 실현 불가능.
   - `u4_realizable_with_ea6` & `u4_retry_nonvacuous`: `EA6` 추가 시 실현 가능하며, 1차 스폰이 `CleanFail`로 실패한 뒤 재시도가 성공해 `ackExec`과 `ackCleanFail`이 한 실행 트레이스에 공존하는 **비공집합 증인**까지 구성적으로 증명.
   - *모듈 분업 경계*: `ReportLiveness.lean`은 1회 재시도 성공(`ea4`)이 보장되는 **비모호 실패 환경에서의 `EA6` 필연성 분리 정리**에 집중하며(`Action.reportQuarantined`는 타입 예비 선언), `Started` 이후 무응답 사망과 격리 종결(`ReportedOk ∨ Quarantined`)은 `MacOSRecovery.lean`이 전담한다.

2. **2단계 Lock-Before-Read, 비대칭 `F_FULLFSYNC`, Split-Brain 금지, 전칭 복구 — [MacOSRecovery.lean](nlc-v02/MacOSRecovery.lean) (11개 정리)**:
   - **2단계 Lock-Before-Read (`read_before_lock_toctou_unsafe`)**: 재기동 호스트가 WAL(`Intent`)을 먼저 읽고 `flock`을 나중에 잡으면, 그 사이 생존 자식이 완료·종료한 뒤 호스트가 낡은 관측으로 재스폰해 **`C = 2` TOCTOU**가 터짐을 반례로 증명.
   - **비대칭 `F_FULLFSYNC` (`asymmetric_fsync_safe`, `started_without_fsync_unsafe`)**: 4상태 스키마 C(`Unissued → Intent → Started → Terminal`)에서 **`Intent`는 `F_FULLFSYNC` 없이(`intentFsync = false`) OS 페이지 캐시만 써도** `C ≤ 1 ∧ NoFalseOk`가 유지됨(동기 호출 전제). 반면 `startedFsync = false`면 D2 재부팅으로 `C = 2` 붕괴. XNU 비결정적 백그라운드 디스크 플러시(`Step.opportunisticDiskFlush`)를 추가해도 전 불변식 유지.
   - **Split-Brain 금지 (`receipt_without_fsync_split_brain`, `no_split_brain_with_receipt_fsync`)**: `receiptFsync = false`면 외부 보고(`reportedOk = true`) 직후 D2 재부팅으로 원장이 `Started`로 되돌아가 **`reportedOk = true ∧ quarantined = true` 원장 분열** 발생. 외부 보고(`U4`) 경로에서 `receiptFsync = true`는 비용 최적화가 아니라 **일관성 필수 조건**임이 증명됨(변조 M6 거부).
   - **전칭 무크래시 복구 (`pre_started_recovers_cleanly`, `receipt_fsync_survives_any_reboot`, `global_deadlock_free`, `host_only_crash_never_quarantines`)**: 존재 양화(`∃ w, Reach ...`)의 증명 무관성 퇴화를 제거하고, **모든 도달 상태**에서 무크래시 전이(`CrashFreeStar`)로 안전 종결·복구됨을 전칭 증명(변조 M5 거부).
   - **상태 수 경계 (`schemaA_unsafe`, `schemaB_prespawn_alias`)**: 2상태(1비트)는 D1에서도 `C = 2` 붕괴; 3상태는 스폰 전 크래시($C=0$)와 부작용 중 크래시($C=1$)가 별칭(alias)되어 불필요한 격리 비용 $c_{\mathrm{quar}}$ 강제.

3. **비대칭 플러시 비용 교차 — [CostCrossover.lean](nlc-v02/CostCrossover.lean) (3개 정리)**:
   - `nominal_crossover_iff`, `zero_nominal_bwc_crossover_iff`, `macos_bwc_reversal`: 3상태 B(`2*cFsync`)와 4상태 C(`2*cFsync + 1*cCache`) 비교 시 양변의 `2*cFsync`가 완전 소거되어, 스키마 C의 추가 비용은 수 ms의 `F_FULLFSYNC`가 아닌 수십 µs의 `cCache` 1회뿐임을 증명.

---

## 4. Layer 2: Rust/Kani 참조 구현 & macOS APFS 실측 ([ref-impl/](ref-impl/))

`nlc-v02`의 추상 전이를 실제 macOS/Rust로 내린 독립 2-크레이트 워크스페이스([CONTRACT_CARD.md](ref-impl/CONTRACT_CARD.md)):

### 4.1 아키텍처 & 형식/실전 검증
- **`nlc-core` (순수 코어, `unsafe_code = "forbid"`, Tier 3 Kani)**: [lib.rs](ref-impl/crates/nlc-core/src/lib.rs)
  - `ReqId` 검증 뉴타입(`[A-Za-z0-9_-]{1,64}`), `HostLockProof` 타입상태(락 없이 `plan_recovery` 호출 자체 컴파일 불가), `WalState` 단조 전이 및 `CleanFailed` 분류, `validate_host_intent_pragmas` & `validate_child_barrier_pragmas` Fail-Closed 검증.
  - **Kani CBMC 6/6 하네스 성공 · 0 실패 · 21/21 `kani::cover!` 도달 확인** (12스텝 유계 상태 머신 + **`kani_bisimulation_matches_lean_spec_table`로 Lean `SpecBisim` 진리표 5+25항목 전수 동치 증명 포함**).
- **`nlc-macos-ref` (초박형 macOS 셸, `unsafe`는 [sys.rs](ref-impl/crates/nlc-macos-ref/src/sys.rs) · [strict_vfs.rs](ref-impl/crates/nlc-macos-ref/src/strict_vfs.rs) 격리)**: [ledger.rs](ref-impl/crates/nlc-macos-ref/src/ledger.rs) · [lib.rs](ref-impl/crates/nlc-macos-ref/src/lib.rs) · [main.rs](ref-impl/crates/nlc-macos-ref/src/main.rs)
  - `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, 정적 감사(`unwrap`/`expect`/`panic`/무근거 `unsafe` 0건), `cargo test` 전원 통과.
  - **커스텀 `"nlc_strict_fullfsync"` SQLite VFS ([strict_vfs.rs](ref-impl/crates/nlc-macos-ref/src/strict_vfs.rs))**: 모든 자식 장벽 커넥션(`init_database`, `Started`, `Receipt`, `Quarantine`, `CleanFailed`)이 기본 `"unix"` VFS를 감싸 `xSync`에서 직접 `fcntl(fd, F_FULLFSYNC, 0)`을 호출하고 실패 시 조용한 `fsync()` 폴백 없이 즉시 `SQLITE_IOERR_FSYNC`로 fail-closed 차단(공개 `sqlite3_vfs`/`sqlite3_io_methods` C ABI만 사용, 내부 구조체 비의존).
  - **2차 `tree.lock` (`TREE_LOCK_FD = 4`) 고아 손자 감지기**: 래퍼 전용 `req.lock`(fd 3, `FD_CLOEXEC` 설정)과 별개로 손자까지 상속되는 `tree.lock`(fd 4, `FD_CLOEXEC` 해제)을 결합해, 래퍼 단독 `SIGKILL` 후에도 손자가 워크스페이스에서 실행 중이면 호스트가 조기 `Quarantined` 대신 `OrphanGrandchildRunning`을 반환해 작업 충돌을 차단.
  - **초기화 부모 디렉터리 순수 `F_FULLFSYNC` (`sync_dir_fullfsync`) + `PRAGMA journal_size_limit = 64 MiB`**: Rust `File::sync_all()`(폴백 없는 순수 `F_FULLFSYNC`)로 원장 디렉터리 초기 플러시 및 미지원 마운트(`ENOTTY`/`ENOTSUP`) 사전 차단을 강제하고, `FlockGuard::drop`은 오직 `close(fd)`만 수행하며 비스폰 해제 경로에서만 명시적 `guard.unlock_and_close()`를 호출하도록 언와인드 안전성을 강화. 이미 격리된 행(`row.quarantined == true`)은 불필요한 `F_FULLFSYNC` 재쓰기 없이 단락.
  - **12종 실전 macOS 결함 주입 테스트** ([fault_injection.rs](ref-impl/crates/nlc-macos-ref/tests/fault_injection.rs)) × **15회 연속 병렬 스트레스(180/180) 통과**:
    1. 정상 생명주기 + `dladdr` 동일 이미지(`dli_fbase`) 번들 SQLite 3.54.1 검증 + PRAGMA 검증
    2. `Started` 전 `SIGKILL` → 무격리 안전 재시도 → `C = 1`
    3. `Started` 후 부수효과 전 `SIGKILL` → `Quarantined`, `C = 0`
    4. 부수효과 후 `Receipt` 전 `SIGKILL` → `Quarantined`, `C = 1` (이중 실행 `C = 2` 차단)
    5. 자식 생존 중 D1 호스트 단독 크래시 → `EWOULDBLOCK` 대기 → 오격리 없이 `ReportedOk`, `C = 1`
    6. 손자 `/bin/sleep 2` 프로세스의 `flock` 상속 차단(`I-G2c` `FD_CLOEXEC` + `fstat(3)` inode 일치 검증)
    7. `ENOENT` 결정론적 `posix_spawn` 실패 → `flock` 보유 상태로 `CleanFailed` 커밋 후 즉시 락 해제
    8. 12-way 동시 워커 `SQLITE_BUSY` 경합 → 12/12 `ReportedOk`, 오격리 0건
    9. 반복 `CrashBeforeStarted` 루프의 `host_run_to_resolution` 타임아웃(`WNOHANG`) 유계 종료
    10. 이미 `Quarantined`된 행에 대한 `Started → Terminal` DB 수준 Split-Brain 거부(`CHECK` + 트랜잭션 가드)
    11. 래퍼 단독 `SIGKILL` + 생존 손자(`/bin/sleep 0.6`) → 호스트 `OrphanGrandchildRunning` 감지 → 손자 종료 후 `Quarantined` 수렴
    12. `"nlc_strict_fullfsync"` VFS 직접 `F_FULLFSYNC` 호출 카운트 확인 + 스레드 국소 오류 주입 시 `fsync()` 폴백 없이 즉시 `SQLITE_IOERR_FSYNC` fail-closed 거부

### 4.2 실구현 & 적대적 리뷰에서 포착·확정된 6대 물리 경계 규약
1. **커넥션 종료 후 스폰 & 호스트 체크포인트 `F_FULLFSYNC`**: 호스트는 `Intent` 트랜잭션 커밋·커넥션 `drop` 후 `posix_spawn`을 호출하며, 호스트 커넥션에도 `PRAGMA checkpoint_fullfsync = ON`을 켜 자동 체크포인트가 자식 장벽 프레임을 `F_FULLFSYNC` 없이 본 DB에 쓰는 구멍을 차단.
2. **번들 업스트림 SQLite 동일 이미지(`dli_fbase`) 검증**: 문자열 블랙리스트 대신 `dladdr(sqlite3_libversion).dli_fbase == dladdr(self_fn).dli_fbase`로 정적 번들링 증명.
3. **`req_id`별 `flock`과 DB 전역 WAL 쓰기 락 분리**: `busy_timeout = 5000ms` + `BEGIN IMMEDIATE` + `SQLITE_BUSY`/`SQLITE_LOCKED` 유계 재시도 루프 필수.
4. **FD 위생(`POSIX_SPAWN_CLOEXEC_DEFAULT` + `I-G2a~c`) & `CleanFailed` 락 보유 커밋**: `CleanReject` 시 `FlockGuard`를 반납받아 락 보유 하에 `CleanFailed`를 커밋.
5. **다중 프로세스 커넥션 초기화 시 불필요한 WAL/DDL 락 회피 *(실증 #5)***: 이미 WAL·테이블이 존재하면 읽기 선확인 후 `PRAGMA journal_mode = WAL`·`CREATE TABLE` 쓰기 락 생략, `read_pragma_snapshot`까지 재시도 루프로 보호.
6. **멀티스레드 호스트의 macOS XNU `posix_spawn`(`fdcopy`→`fdexec`) 일시적 `flock` 참조 유지 방어 *(실증 #6 + 언와인드 안전화)***: 멀티스레드 프로세스에서 스레드 A가 `O_CLOEXEC` 락 FD를 닫는 순간 타 스레드가 `posix_spawn` 중이면 XNU `fdcopy`→`fdexec` 구간 동안 수 ms간 `flock`이 유지됨 → `Drop`에서는 `G2` 안전 기본값으로 `close(fd)`만 수행하고(패닉/조기반환 언와인드가 생존 자식의 공유 `fileglob` 락을 벗기는 위험 차단), 비스폰 해제 경로임이 확정된 지점에서만 명시적 `guard.unlock_and_close()`로 `flock(LOCK_UN)` + `close(fd)`를 실행.

### 4.3 macOS APFS 실측 지연 (`nlc-macos-ref bench`, release, 번들 SQLite 3.54.1, `n=100`, 3회 측정)

| 측정 항목 | 설명 | 중앙값 (3회 범위) | p95 범위 |
| :--- | :--- | :---: | :---: |
| **`c_cache`** | `synchronous=NORMAL` `Intent` 커밋 | **45 ~ 93 µs** | 89 ~ 180 µs |
| **`c_fsync`** | `synchronous=FULL, fullfsync=ON, checkpoint_fullfsync=ON` (실제 `F_FULLFSYNC`) | **2,904 ~ 3,784 µs** | 4,006 ~ 5,078 µs |
| **`c_fsync / c_cache`** | 비대칭 플러시 비용 비율 | **40.7× ~ 66.0×** | — |
| **`c_flock`** | 신규 `open + flock(LOCK_EX\|LOCK_NB) + close` | **58 ~ 95 µs** | — |
| **`c_spawn_e2e`** | 전체 `posix_spawn` + 자식 장벽 2회 + 부수효과 + `waitpid` + `ReportOk` | **23,897 ~ 26,366 µs** | — |

---

## 5. Layer 3: 다중 요청·닫힌 루프·확률 정확 하한($2\sqrt{3}-1$)·$\gamma$ 상전이 통합 이론 ([nlc-v03/](nlc-v03/), 80개 정리 · 공리 0)

1. **`T4v3` 범용 Primal($\epsilon$-slack) + 전역 Dual + $\alpha$-BWC 검증기 — [T4v3Cert.lean](nlc-v03/T4v3Cert.lean) (10개 정리)**:
   - `low ≤ high` $\epsilon$-slack 구간으로 13자리 분모 폭발 없이 `scale = 1` 정수 증명서 지원.
   - `bwc_upper`, `bwc_lower`, `bwc_dominates`: 동일 `den`·`scale`의 두 제어기 간 무한 지평 $\alpha$-BWC 엄격 지배를 Lean 내부에서 0공리로 직접 증명.
   - `dual_lower_bound`, `primal_dual_gap`: Bellman/LP 이중 잠재함수 `V : W → Nat`로 **도달 가능 상태에서 적법한(`PolicyLegal`) 임의 메모리 타입 `M`(무한 이력 포함)의 모든 결정론적 피드백 정책**에 대한 전역 하한과 최적성 갭 증명 *(유한 상태 평균 비용 MDP에서는 정상 결정론 정책이 확률 정책의 하한도 달성하므로 표준 MDP 이론상 동일 하한 유지)*.

2. **APFS 실측 기반 다중 요청 인증 — [MultiReqMacOS.lean](nlc-v03/MultiReqMacOS.lean) (6개 정리)**:
   - `ref-impl` 실측치(`cCache=93`, `cFsync=3784`, `cFlock=95`, `cSpawnBase=18420`, `cQuar=1000000` µs — `baseC = 26,176 µs`가 실측 E2E와 일치, 스폰 전 크래시에서 `2*cFsync` 이중 계상 제거)와 관측 피드백(`O = Bool`)을 `Calm ↔ Busy` 상관 플랜트에 탑재.
   - **Schema B vs C**: B는 `[28,527, 28,528] µs` / 최악 `1,003,879 µs`; C는 `[26,176, 26,177] µs` / 최악 `26,364 µs` (**최악 38.1× 절감**).
   - **Primal–Dual 최적성 갭 (`correlated_dual_certified`, `schemaC_primal_dual_gap`)**: `Regime` 관측 가능 무한 메모리 정책 포함 전역 하한이 **`g* = 26,106 µs`**이며, 0비트 경합 기억의 Schema C가 모든 적법 결정론적 피드백 정책 대비 **`71 µs`(< 0.28%) 이내**임을 증명.
   - **$\alpha$-BWC 역전 (`schemaC_dominates_schemaB_zero_crash_bwc`)**: 명목 크래시율 **0% (`Calm` 단독)**에서도 오염률 **$\alpha = 1/10000$ ($0.01\%$)**에서 Schema C가 B를 무한 지평 엄격 지배.

3. **제2 실전 플랜트: 원격 AI 쿼터 소진 & 쿨다운 라우팅 (0비트 vs 1비트 기억력 트레이드오프) — [QuotaCooldownPlant.lean](nlc-v03/QuotaCooldownPlant.lean) (6개 정리)**:
   - 원격 AI 모델 쿼터 소진·쿨다운 라우팅(정상 원격 `1s`, 스로틀 타임아웃 `20s`, 로컬 폴백 `5s`, 잡음 관측 `90%/80%`)을 `T4v3`에 정식화.
   - **0비트 최선 정책(항상 폴백 `5.00 s`, 항상 원격 `7.33 s`) vs 1비트 RollingMemory (`policy1Bit`: `3.60 s`)**: **단 1비트의 기억으로 최선 0비트 정책 대비 비용 28.0% 절감**(`policy1Bit_beats_best_0bit_nominal`), 상태 전지적(clairvoyant) MDP 완화 하한 `g* = 2.33 s` 대비 갭 `≤ 1.27 s` 인증(`quota_1bit_primal_dual_gap`, `M8` 변조 거부 — `g*`는 90%/80% 관측 잡음까지 제거한 하한이므로 실제 POMDP 이론적 최적해 대비 1비트 정책의 순수 기억 손실은 `1.27 s`보다 더 작음).

4. **`U3` 다중 요청 슬라이딩 윈도우 & 실전 SQLite 원장 모델 — [SlidingWindowU3.lean](nlc-v03/SlidingWindowU3.lean) (6개 정리 · `M4`/`M12` 변조 거부)**:
   - **순수 슬라이딩 윈도우 (`sliding_window_safe`, `sliding_window_age_K_unsafe`)**: 모든 중복 재시도가 직전 출현 후 `< K` 요청 이내에 도착(`BoundedRetryAge K`)하면 용량 `K` 리프레시 FIFO(LRU) 창이 `C ≤ 1` 보장(`M4`: `d ≤ K` 변조 거부); 반대로 모든 `K : Nat`에 대해 간격 `= K`인 구체 스트림 `0 :: (rangeFrom 1 K ++ [0])`이 `C = 2` 강제.
   - **실전 다중 요청 원장 (`ProdLedger`: 4개 정리 · `M12` 변조 거부)**: 실제 SQLite 구현의 핵심 구조인 **비퇴거 `pinned` 테이블(`Intent`·`Started`·`Quarantined`) + 읽기 전용(0-쓰기) 단조 TTL `closed` 영수증 테이블 + 상한 `K_max` Fail-Closed `EBUSY` 배압**을 정식화:
     - `prod_ledger_readonly_ttl_safe`: 단조 타임스탬프와 완료 후 `< ttl` 내 재시도(`ValidProdTrace`) 하에서 **히트 시 타임스탬프 갱신(WAL 쓰기) 0회**로도 모든 `K_max`·`ttl`에서 `C ≤ 1` 보장(`M12`: `ts ≤ tF + ttl` 변조 거부).
     - `prod_ledger_pinned_active_never_reexecutes`: `pinned`(활성/격리) 행은 임의의 타 요청 폭주·시간 점프·`K_max` 초과에도 절대 퇴거·재실행되지 않음.
     - `prod_ledger_backpressure_never_evicts_unexpired`: 모든 도착 스텝에서 미만료 영수증은 절대 퇴거되지 않으며, 히트 시 원장 상태가 문자 그대로 불변(0-쓰기).
     - `prod_ledger_force_evict_unsafe`: Fail-Closed `EBUSY` 배압 대신 `K_max` 초과 강제 퇴거를 쓰면, 모든 `K_max : Nat`과 `ttl > 0`에서 **재시도 지연 `0 < ttl`**인 `overflowTrace K_max`에서 즉시 **`C = 2`** 발생.

5. **네트워크 비동기 워커 공리계 $\mathcal{G}_{\text{mailbox}}$ + 무서버 POSIX `link()` 묘비 프로토콜 — [MailboxFencing.lean](nlc-v03/MailboxFencing.lean) (6개 정리)**:
   - `without_fencing_stale_overwrite_unsafe` · `with_monotonic_fencing_no_stale_overwrite` · `with_monotonic_fencing_safe` · `fencing_blocks_stale_epoch_apply`: 다중 쓰기 가변 리소스에서의 구 에포크 덮어쓰기 차단 및 단일 요청 `C ≤ 1 ∧ NoFalseOk`.
   - **무서버 POSIX `link()` 묘비 프로토콜 (`link_tombstone_single_winner`, `link_receipt_never_overwritten`, `M7` 변조 거부)**: 상시 가동 펜스 서버가 없는 파일 기반 메일박스를 위해 에포크별 슬롯(`receipts/<task_id>.e<epoch>.yaml`)에 덮어쓰기 금지 `link()`(`EEXIST`)를 적용하는 2자 비동기 경쟁(워커 커밋 vs 컨트롤러 묘비 봉인)을 정식화해 **전 에포크에 걸쳐 최대 1개의 승리 영수증($R \le 1$)만 커밋되며 커밋된 영수증은 절대 덮어쓰이지 않음**을 증명.
   - *외부 부수효과 $C \le 1$ 확장 규약*: (1) 워커는 에포크별 격리 경로/브랜치(`e<epoch>`)에만 쓰고 승리 영수증 에포크만 최종 반영, (2) 동일 로컬 파일시스템 내 `write → sync_all(tmp) → close(tmp) → link(tmp, slot) → sync_all(parent_dir) → unlink(tmp)`, (3) 컨트롤러 크래시 복구 시 `EEXIST` 슬롯 본문(`Receipt` vs `Tombstone`) 파싱 분기.

6. **경량 기계적 Lean ↔ Rust 전이표 전수 동치 검증 — [SpecBisim.lean](nlc-v03/SpecBisim.lean) (2개 정리 + `lean --run` 교차 검사)**:
   - Lean 4에서 증명된 5상태 복구 진리표 + 25항목 단조 전이표를 `lean --run SpecBisim.lean`으로 추출해 `nlc-v03/verify.sh`가 `nlc-core`의 상수 테이블과 대조하고, `nlc-core`의 `cargo test` 및 `cargo kani`(`kani_bisimulation_matches_lean_spec_table`)가 Rust 구현 함수와 전수 일치함을 기계적으로 검증.

7. **Track 3 닫힌 루프 동적 쓰기-보존 한계 — [Track3ClosedLoop.lean](nlc-v03/Track3ClosedLoop.lean) (5개 정리 · `M9` 변조 거부)**:
   - `RollingMemory_v2` Track 3의 1스텝 정적 비교 착시(`keep`이 `5/6`처럼 보임)를 해소하고, **모든 16개 결정론적 1비트 갱신 규칙**과 모든 읽기 함수 `(d, e)`의 무한 지평 정상상태 마르코프 체인을 정확히 분류:
     - **4개 패리티 계열 규칙**(`q' = x ∧ ¬q` 등 `A+B=3`): 유일한 닫힌 루프 보존 상한 **`(P_preserve, P_write) = (2/3, 5/6)`** (합 `3/2`).
     - **2개 덮어쓰기 규칙**(`q' = x`, `¬x`): **`(1/2, 1)`** (합 `3/2`).
     - **나머지 10개 규칙**(`keep`, `flip`, `XOR`, `XNOR`, `OR`, `AND`, 상수): 모두 **`(1/2, 1/2)`** (합 `≤ 1`)로 붕괴 — 특히 `keep`은 1스텝 정적 `5/6`에서 닫힌 루프 `1/2`로 급락함을 공리 0 Bellman 증명서로 봉인(`closed_loop_preserve_ceiling`, `closed_loop_non_parity_preserve_half`, `closed_loop_sum_ceiling`, `closed_loop_trivial_collapse`, `closed_loop_pareto_attained`).

8. **Track 1 2비트 확률 Moore `W = 3` 자원 분리 정리 쌍 — [Track1RandomPareto.lean](nlc-v03/Track1RandomPareto.lean) (6개 정리 · `M10` 변조 거부)**:
   - `RollingMemory_v2/T1Random.md`의 미해결 "`W = 3` 경계에서 $E < 3$이 가능한가?" 질문을 **독립 추첨(2층) vs 결합 추첨(3층)**의 날카로운 자원 분리로 완전히 해결:
     - **2층 불가능성 (`tier2_cannot_beat_w3`, `tier2_w_le_3_has_cost3_invariant`, `tier2_w_le_3_forces_nominal_ge_3`)**: 갱신 확률과 출력 확률을 독립 추첨하는 **임의의 유리수 2층 제어기**는 순수 `Nat` 반대부호 항등식 `q1Num + u00*d1 = q0Num + u01*d0`에 의해 3주기(`0*`, `1*`, `(01)*`)만으로 **`W_obliv ≥ 3`**이며, `W_obliv ≤ 3`이면 반드시 양 입력(`0, 1`) 불변 0편향 신념 `p*`가 존재해 매 지평 `n`마다 **`E ≥ 3`**이 강제됨.
     - **3층 `W = 3` 벽 붕괴 (`tier3_die6_nominal_and_adaptive_break_3`, `tier3_near_sqrt3_nominal_bound`, `tier3_near_sqrt3_oblivious_w_breaks_3`)**: 같은 스텝에서 `(갱신표, 출력표)` 쌍을 함께 추첨하는 정본 3층(`T1Controller.lean`, 여전히 순수 Moore형)에서는:
       - 6면 주사위 4표(`D = 6: 2, 2, 1, 1`)만으로 **`E ≤ 67/27 ≈ 2.4815`** AND 내 메모리 `q`를 읽는 **적응적 적대자 상대로도 `W_adapt ≤ 59/21 ≈ 2.8095 < 3`** 돌파!
       - 5표 등화기(`D = 30: 11, 7, 5, 4, 3`)는 2조각 볼록 선형 신념 잠재함수(`beliefPot`)로 **모든 길이 `n`의 임의 비적응적 입력열 `xs`**에 대해 **`W_obliv ≤ 557/225 ≈ 2.4756 << 3`** (`E ≤ 1477/600 ≈ 2.4617`, 이론 등화 극값 $2\sqrt{3}-1 \approx 2.4641$ 근접, `M10` 변조 `557 → 556` 거부) 달성!
   - **일반 비용표 $(a, u, b)$의 $\gamma$-상전이 형식 증명 — [Track1GammaPhase.lean](nlc-v03/Track1GammaPhase.lean) (5개 정리 · 공리 0 · `M13` 변조 거부)**:
     - 임의의 정수 비용 `a < u < b` (`CostSpec`)와 무차원 비율 $\gamma = \frac{u - a}{b - a} \in (0, 1)$에 대해 **결정론 vs 확률 제어기의 완전한 상전이 지도**를 공리 0으로 증명(비공식 $\gamma = 1/3$ 직관을 패리티 상태의 정확한 조건부 적중률 `75% = 3/4`로 정밀 교정):
     - **`det_gamma_le_quarter_univ_optimal` ($\gamma \le 1/4$, `4*(u-a) ≤ b-a`)**: 전체 `16 × 9 = 144`개 결정론적 2상태 Moore 표(전용+범용 포함)에 대해 24-배율 정수 Bellman 잠재함수로 `4 * hit ≤ 3 * used`를 전수 인증(`M13`: `72 → 71` 변조 거부)해, 어떤 결정론적 표도 순수 범용 $u$를 이길 수 없음을 증명.
     - **`det_hybrid_beats_universal_and_pure_spec` ($1/4 < \gamma < 3/8$)**: 명시적 결정론 하이브리드 패리티 제어기(`tblHybridParity`: `u=1000`, `r0=.univ, r1=.one`)가 평시 비용 `(8u + 3a + b)/12`로 **순수 범용($u$)과 전체 64개 순수 2전용 표의 `2/3`-적중 하한($(2a+b)/3$)을 동시에 엄격 지배**함을 증명.
     - **`rand_shatters_det_quarter_wall` (모든 $\gamma \in (0, 1)$ — 결정론 $1/4$ 벽 돌파!)**: 2표 확률 혼합 `mixCtrl` (`(D-1)·OverwriteUniv + 1·KeepSpec`, `D = 2(b-a)`)은 모든 결정론 144개 표가 $u$에 갇히는 **$\gamma \le 1/4$ 구간을 포함해 모든 $a < u < b$에서** 엄격히 $E < u$ (`mixNomRateNum < 4*D*u`)를 달성.
     - **`rand_gamma_ge_half_univ_eliminated` ($\gamma \ge 1/2$, `b-a ≤ 2*(u-a)`)**: 임의의 3층 분포 `d : GenJointDist`에 대해 `elimUniv d`가 모든 `.univ`를 50:50 전용으로 치환하면서 신념 전이를 완벽 보존하고 **모든 비적응적 입력열 `xs`와 명목 비용 `nomMass`에서 비용을 증가시키지 않음**을 증명(단, 단일 요청 분산 0 하드 데드라인 제약은 예외).
     - **`rand_gamma_lt_half_all_three_routes_active` ($0 < \gamma < 1/2$, `2*(u-a) < b-a`)**: `mixCtrl`이 3경로(`.zero`/`.one`/`.univ`)+1비트 기억을 모두 활용해 **평시 $E < u$**와 **적응적 최악 $W_{\text{adapt}} < (a+b)/2$**를 동시 달성함을 증명.
9. **Track 1 3층 $\Delta^{63}$ 전역 비볼록 정확 무리수 하한 $2\sqrt{3} - 1$ 완전 마감 — [Track1RandomLowerBound.lean](nlc-v03/Track1RandomLowerBound.lean) · [Track1LowerBoundCert.lean](nlc-v03/Track1LowerBoundCert.lean) · [Track1ExactLowerBound.lean](nlc-v03/Track1ExactLowerBound.lean) · [Track1ExactCert.lean](nlc-v03/Track1ExactCert.lean) + `Track1ExactCert1..5.lean` (총 28개 정리 · 공리 0 · `M11`/`M14`/`M15` 변조 거부)**:
   - **1차 아핀 기준선 (`Track1RandomLowerBound` 9개 + `Track1LowerBoundCert` 2개 · `M11` 거부)**:
     - 4차원 중심-반지름 고정소수점 아핀 산술(`SAa`) + 20-체크 라그랑주 쌍대(`check20_sound`) + 6-사이클 누적 귀납(`verifyTree_sound`) + 1,277리프(58개 `rfl` 청크, 114 KB)로 **`tier3_obliv_lower_bound`** ($W_{\text{obliv}} \ge 12/5 = 2.40$ on $\Sigma_6$) 및 **`tier3_pareto_sandwich`** ($12/5 \le W_{\text{obliv}}^* \le 557/225$) 봉인.
   - **정확 무리수 하한 $2\sqrt{3} - 1$ 하이브리드 마감 (`Track1ExactLowerBound` 10개 + `Track1ExactCert1..5` 5개 + `Track1ExactCert` 2개 · `M14`/`M15` 거부)**:
     - **순수 `Nat` 무리수 명세 (`CycleCostGe2Sqrt3Sub1`)**: `Real`·`sqrt`·`Mathlib` 없이 `12 * (den * den) ≤ (cost + den) * (cost + den)` ($\iff \mathrm{cost}/\mathrm{den} \ge 2\sqrt{3}-1 \approx 2.464101615\ldots$)로 표현해 양 Lean 버전(4.16.0 & 4.33.1) **공리 의존성 0** 유지.
     - **1단 — 국소 $\mathbb{Z}[\sqrt{3}]$ 정확 대수 (`local_box_exact_sound`, `polyPosOnBox_sound`)**: 극소점 $p^* = (0, \frac{3-\sqrt{3}}{2}, 1-\frac{1}{\sqrt{3}}, \frac{3-\sqrt{3}}{2})$의 1차원 계곡 곡률($\Delta V \approx 2.5 r^2$)이 1차 AA 래핑 오차($\approx 15 r^2$)보다 얕은 문제를 돌파하기 위해, 국소 상자 $B_{\mathrm{loc}}(1/128)$ 위에서 $\mathbb{Z}[\sqrt{3}]$ 평행이동 좌표 $(w_0, w_1, w_2, w_t)$, 9개 커널 `rfl` 다항식 양수성 증명서, 정확한 Fréchet–Hoeffding 경계(`jd_dz_abs_le_p1/p0`) 및 0-편향 조합 $F_A..F_D$로 정확히 $\ge 2\sqrt{3}-1$을 해석적으로 증명.
     - **2단 — 외부 2차 Taylor Model (`Tm2`, 4×4 헤시안 + `loSep`) + 1차 AA 하이브리드 B&B (`verifyLeafTm2_sound`, `verifyExactTree_sound`)**: 3차 잔차 포함 2차 테일러 역수(`Tm2.invPos`)와 대각 2차 완성 하한(`loSep`)을 0공리 검증기로 구현해, 외부 $\mathcal{F} \setminus B_{\mathrm{loc}}(1/128)$을 엄격히 $2\sqrt{3}-1$ 위인 유리수 `3027889 / 1228800 ≈ 2.46410238`(`M14`: 1 ULP 아래 `3027888` 변조 거부)에서 **외부 1,603리프(AA 702 + Lf01 1 + 2차 TM2 900, 972 스테이지) + 국소 $\mathbb{Z}[\sqrt{3}]$ 3리프 + 대칭 가지치기 333리프**(5개 독립 병렬 파트 + 메인, 326개 `rfl` 청크, 225 KB)로 완전 폐쇄(`M15`: TM2 Fréchet–Hoeffding 부호 플래그 변조 거부).
     - **최종 정리**: **`tier3_exact_2sqrt3_minus_1_lower_bound`** ($\forall d \in \Delta^{63},\; \mathrm{jdValid}(d) \implies \mathrm{HasCycleGe2Sqrt3Sub1}(d)$) 및 **`tier3_exact_pareto_sandwich`** (**$2\sqrt{3}-1 \approx 2.46410 \le W_{\text{obliv}}^* \le 557/225 \approx 2.47556$**, 하한 갭 `0.0000` 완전 해소).
   - **선행연구 문헌 위치**: (1) 전이 직후 상태 $q'$ 출력 병목(Hellman–Cover 1970 / Feder–Merhav–Gutman 1992의 일반화), (2) 불완전 기억 행동전략의 Kuhn 정리 붕괴 및 `0.024` 비볼록 쌍대 갭(Piccione–Rubinstein 1997 / Tewolde et al. 2023–2024), (3) 음의 기울기 아핀 신념 사상에서의 비-Sturmian `0011` 주기 활성화(Bousch 2000 / Jenkinson 2006·2019), (4) Lean 4 반사 2차 Taylor Model + 국소 대수 2단 전역 최적화 인증 파이프라인(LeanCert / Thomson 문제 형식화 계보).

---

## 6. Layer 4: 실전 운영 코드 감사 사례 연구 (익명화)

도출된 6대 물리 규약과 $\mathcal{G}_{\text{mailbox}}$ 공리를 실제 운영 중인 **로컬 macOS Rust 데몬**과 **파일 기반 비동기 원격 워커**에 읽기 전용으로 대조한 결과, 기존 테스트·린트를 통과하던 코드에서 **총 12건의 실전 결함**이 확인됐다:

### A. 로컬 macOS Rust 데몬 감사 (8건: Critical 3 · High 3 · Med/Low 2)
- **Critical 1 — 시스템 `libsqlite3.dylib` 동적 링크**: `Cargo.toml`에서 `rusqlite` `bundled` 피처가 누락되어 `otool -L` 검사 결과 실배포 바이너리 전체가 Apple `/usr/lib/libsqlite3.dylib`(`F_BARRIERFSYNC` 치환 패치)에 링크돼 있었음.
- **Critical 2 — `fullfsync` / `checkpoint_fullfsync` 전면 미설정**: 전체 8개 SQLite WAL DB가 `synchronous=NORMAL`, `fullfsync=OFF`, `checkpoint_fullfsync=OFF`로 운영 중.
- **Critical 3 — 열린 WAL 커넥션 보유 중 멀티스레드 `fork()` 폴백**: 6개의 장기 SQLite WAL 커넥션을 연 멀티스레드 데몬이 자식 스폰 시 `.pre_exec(|| libc::setsid())`를 등록해 Rust `std`가 macOS `posix_spawn`을 끄고 `fork()`+`exec()`로 강제 폴백 중. *(수정 시 `POSIX_SPAWN_SETSID`는 XNU `kern_exec.c`에서 `file_actions` 이후 실행되므로 PTY CTTY 획득에 `ioctl(TIOCSCTTY)` 명시 호출이 필요.)*
- **High 4~6**: `BEGIN DEFERRED` 읽기→쓰기 승격 및 `SQLITE_BUSY` 재시도 루프 0건(주의: `fullfsync=ON` 적용 시 쓰기 락 점유가 41~66배 길어지므로 반드시 동시 배포 필수), Check-Then-Act TOCTOU 및 `write_file` `sync_all`/부모 디렉터리 `fsync` 누락, 리소스 브로커가 `kill(daemon_pid, 0)`으로 배타 리스를 회수해 데몬 재시작 시 `launchd` 입양 생존 자식과 충돌 가능.

### B. 파일 기반 비동기 원격 워커 감사 (4건: Critical 2 · High 1 · Med/High 1)
- **Critical 1 — 단조 펜싱 토큰 부재 & 실운영 덮어쓰기 흔적 포착**: 패킷·클레임·영수증·수용측 어디에도 `fence_epoch`가 없었고, 실제로 **이미 아카이브 완료된 이전 패킷과 같은 이름의 영수증 파일에 후속 작업 결과가 새로 덮어씌워진 흔적**이 디스크에서 직접 확인됨.
- **Critical 2 — 만료 패킷 미격리 & 재기상 루프**: 만료된 패킷이 `inbox/`에 방치돼 상태 조회가 계속 대기 건수를 응답하고 원격 훅/크론이 만료 패킷을 반복 기상·실행할 위험.
- **High/Med 3~4**: 발행·아카이브·원격 쓰기 경로의 부모 디렉터리 `fsync` 누락, 아카이브 중복 검사에서 `*.expired.yaml`이 누락돼 만료 격리 배포 시 동일 ID 중복 재발행 회귀 가능(반드시 단일 PR 동시 패치 필요).

---

## 7. 증명 범위 경계 & 자가 식별 공격 포인트 (리뷰어용 Attack Surface)

1. **Lean ↔ Rust 정제 경계 *(순수 코어 전수 동치 완료 · 전체 AST/OS 정제는 잔여)***:
   - 순수 결정 코어(`plan_recovery`, `can_transition_to`)는 [SpecBisim.lean](nlc-v03/SpecBisim.lean) + `nlc-core` Kani/단위 테스트로 유한 도메인(5 + 25) 100% 전수 동치를 기계적으로 닫았다. 다만 `sys.rs` `unsafe` 셸과 SQLite C 엔진 자체에 대한 전체 기계 정제 증명(Aeneas/Verus)은 잔여 TCB다.
2. **실제 물리 전원 차단(`D2 OS Reboot`) 시험 *(런타임 VFS 폴백 & 고아 손자 경계는 v1.3에서 해소)***:
   - 런타임 `"nlc_strict_fullfsync"` VFS 래퍼(조용한 `fsync()` 폴백 차단)와 2차 `tree.lock` 고아 손자 감지기(`OrphanGrandchildRunning`)는 `ref-impl` v1.3에서 구현·결함 주입 검증을 마쳤다. 잔여 물리 TCB는 실제 하드웨어 강제 전원 차단 시험(SSD/APFS 컨트롤러의 `F_FULLFSYNC` 준수)이다.
3. **`SlidingWindowU3` 실전 원장 확장 완료 (`v1.6`) 및 잔여 분산 경계**:
   - `v1.6`에서 `ProdLedger`(비퇴거 `pinned` 활성/격리 + 읽기 전용 0-쓰기 단조 TTL `closed` + `K_max` Fail-Closed `EBUSY` 배압 + 강제 퇴거 `C = 2` 반례)를 0공리로 봉인했다. 잔여 경계는 단일 호스트 단조 시계 전제(분산 다중 노드 비단조 벽시계 환경은 별도 논리 시계 필요).
4. **순수 이론 과제 (`RollingMemory_v2` 계승 — Open Problem #1~#4 전부 0공리 마감 완료)**:
   - Track 3 닫힌 루프(`Track3ClosedLoop.lean`), Track 1 `W = 3` 자원 분리(`Track1RandomPareto.lean`), 일반 $\gamma$ 완전 상전이(`Track1GammaPhase.lean`), 그리고 **3층 $\Delta^{63}$ 전역 비볼록 정확 무리수 하한 $W_{\text{obliv}}^* \ge 2\sqrt{3}-1$** (`Track1ExactLowerBound.lean` + `Track1ExactCert1..5.lean` + `Track1ExactCert.lean`, 하이브리드 2차 Taylor Model + $\mathbb{Z}[\sqrt{3}]$ 국소 대수, 0공리 Lean 4.16.0 & 4.33.1)까지 전부 기계적으로 마감되었다.
   - 잔여 순수 이론 확장 지점은 유리수 유한 분모 제어기 수열 $d_k$의 상한이 정확히 $2\sqrt{3}-1$로 수렴하는 등화기 열의 형식화(현재 유한 분모 상한은 $D=30$에서 `557/225 ≈ 2.47556`, 하한 $2\sqrt{3}-1$ 대비 `0.01145` 이내) 및 일반 $b \ge 3$비트 / 비대칭 $(a, u, b)$ 정확 무리수 곡선 확장이다.

---

## 8. 1분 독립 재현 가이드 (Reproduction Commands)

**검증 환경 기준**: `aarch64-apple-darwin` (macOS), `Lean 4.16.0` & `Lean 4.33.1`, `rustc 1.99.1`, `cargo-kani 0.68.0` (`CBMC 6.11.0`).
저장소 루트에서 표준 도구만으로 전 계층을 독립 재현할 수 있습니다:

```sh
# 1. Layer 1 (nlc-v02: Lean 4.16.0 & 4.33.1, 18/18 0공리, 6/6 오류 주입 거부)
./nlc-v02/verify.sh

# 2. Layer 3 (nlc-v03: Lean 4.16.0 & 4.33.1, 80/80 0공리, SpecBisim 교차 검증, 15/15 의미론적 오류 주입 거부)
./nlc-v03/verify.sh

# 3. Layer 2 (ref-impl: 표준 Cargo 검증 + 12종 결함 주입 + Kani Tier 3 6/6 · 21/21 cover)
( cd ./ref-impl \
  && cargo fmt --all -- --check \
  && cargo clippy --all-targets -- -D warnings \
  && cargo test \
  && cargo kani -p nlc-core )
```

---

## 9. 외부 리뷰어에게 던지는 구체적 질문 (Review Prompts)

1. **형식 건전성**: `nlc-v02`(18개) 및 `nlc-v03`(80개, `Track1ExactLowerBound`/`Track1ExactCert` 정확 무리수 $2\sqrt{3}-1$ 하한 · `SlidingWindowU3` `ProdLedger` · `Track1GammaPhase` · `Track3ClosedLoop` · `Track1RandomPareto` 포함)의 공개 정리 명세에 남은 공집합화(vacuity)·증명 무관성 퇴화·누락된 필수 가설이 있는가?
2. **OS/SQLite 잔여 경계**: 커스텀 `"nlc_strict_fullfsync"` VFS(비폴백 `F_FULLFSYNC`)와 2차 `tree.lock` 고아 손자 감지기까지 봉인한 현재 `ref-impl`에서, 실제 macOS APFS + SQLite WAL + `flock` + `posix_spawn` 조합에 남은 치명적 엣지 케이스가 있는가?
3. **실전 이식 & 스테이징 우선순위**: `ProdLedger`(단조 TTL + `K_max` 배압)까지 형식화된 현재 상태에서, 파일박스 무서버 `link()` 묘비 프로토콜의 워커 외부 부수효과 에포크 스테이징과 로컬 데몬 `fullfsync` + `SQLITE_BUSY` 동시 이식의 우선순위·배포 함정은 충분한가?
4. **학술·공학 포지셔닝**: 이 4계층 양방향 폐루프(`G-first Lean 0공리 연역 ↔ Kani/SpecBisim Rust 코어 ↔ 실전 OS 결함 주입 & 실측 ↔ 운영 코드 감사`)에서 가장 독창적이거나 보강해야 할 연결 고리는 무엇인가?
