# $\mathcal{G}$-First OS 계약 연역에서 물리 접지까지: macOS 크래시 안전 프로세스 감독과 무서버 파일박스의 Lean 4 공리 0 양방향 폐루프 형식 검증

> **시스템 · 형식 검증 통합 논문 (Korean Edition)**
>
> - **영문 LaTeX 원고**: [`g-first-os-verification.tex`](g-first-os-verification.tex) · [`references-sys.bib`](references-sys.bib)
> - **형식 검증 · 참조 구현 정본**: [`../nlc-v02/`](../nlc-v02/) · [`../ref-impl/`](../ref-impl/) · [`../nlc-v03/`](../nlc-v03/)
> - **작성일**: 2026-12-26

---

## 초록 (Abstract)

AI 코딩 에이전트가 시스템 코드베이스(프로세스 감독 데몬, SQLite WAL 원장, 리소스 브로커, 비동기 파일박스 워커 등)의 대부분을 작성하는 환경에서는, 기존 단위 테스트·엄격한 Rust 린트·개별 함수 Kani 유계 검증을 모두 통과한 코드에서도 구조적 크래시 복구 결함이 반복적으로 살아남는다. 대표적으로 크래시–재개 시 외부 부수효과 중복 실행($C = 2$), 외부 성공 응답과 내부 원장 사이의 원장 분열(Split-Brain), 공허 통과(vacuity), 그리고 추상 모델과 실제 OS/라이브러리 거동 사이의 괴리가 그것이다.

본 논문은 macOS/APFS, SQLite WAL, Rust/Kani, 그리고 **Lean 4 공리 0**(`propext`·`Classical.choice`·`native_decide` 전부 0, Lean 4.16.0 & 4.33.1 양 버전 검증)을 하나의 **양방향 폐루프(Bidirectional Closed-Loop)**로 결합한 **$\mathcal{G}$-first 계약 우선 검증 프레임워크**를 제안한다. 관측된 실패 모드를 열거하는 열린 목록(블랙리스트) 대신, 공식 OS·라이브러리 사양이 명시적으로 약속하는 최소 성질($\mathcal{G}_{\mathrm{macOS}}$, $\mathcal{G}_{\mathrm{mailbox}}$)만 공리(화이트리스트)로 채택하고 비약속 영역은 전부 적대적 비결정으로 열어 아키텍처를 연역한다. 이어 실제 Mac Studio 하드웨어에서 참조 구현과 결함 주입으로 숨은 OS 물리 함정을 반증·실측한 뒤, 그 실측 지연 상수를 다시 무한 지평 Primal–Dual Lean 4 증명에 역주입하고, 도출된 계약으로 실운영 시스템까지 감사한다.

1. **Layer 1 · $\mathcal{G}_{\mathrm{macOS}}$ 단일 요청 계약 연역 (`nlc-v02`, 18개 0공리 정리 · 6/6 오류 주입 거부)**: 호출자 보고 진행성(`U4`)을 넣는 순간 양성 영수증(`EA6`)이 수학적으로 필수임을 증명하고, WAL 선조회 시 $C=2$ TOCTOU(→ 2단계 Lock-Before-Read 필수), `receiptFsync=false` 시 Split-Brain(`reportedOk ∧ quarantined`), 그리고 **`Intent`는 페이지 캐시 · `Started`/`Receipt`만 `F_FULLFSYNC`하는 비대칭 플러시**가 전칭 무크래시 복구를 보존하면서 `2*cFsync`를 소거함을 증명했다.
2. **Layer 2 · Rust/Kani 접지 & macOS/APFS 물리 함정 6종 봉인 (`ref-impl`, 3,905줄 Rust, Kani 6/6 · 21/21 `cover!`, 12종 결함 주입 × 15회 = 180/180 통과)**: 실제 macOS 접지 과정에서 Apple `/usr/lib/libsqlite3.dylib`의 `F_BARRIERFSYNC` 치환, 업스트림 `os_unix.c`의 조용한 `fsync()` 폴백, `launchd` PID 1 입양에 의한 `waitpid` 무력화, XNU `posix_spawn`(`fdcopy→fdexec`) 일시 락 유지, 고아 손자 부수효과 등 6대 물리 경계를 포착하고, 커스텀 fail-closed `"nlc_strict_fullfsync"` VFS, 2차 `tree.lock` 고아 손자 감지기, `HostLockProof` 타입상태, 기계적 Lean↔Rust 전이표 전수 동치(`SpecBisim`)로 봉인했다.
3. **Layer 3 · APFS 실측 역주입 `T4v3` Primal–Dual & 다중 요청·무서버 펜싱 (`nlc-v03`)**: 실측 APFS 지연(`c_cache` 45–93 µs vs `c_fsync` 2.9–3.8 ms, **41–66배**)을 $\epsilon$-slack Primal–Dual + $\alpha$-BWC 검증기에 역주입해, 0비트 4상태 Schema C가 무한 메모리 최적 하한(`26,106 µs`) 대비 **`71 µs`(< 0.28%)** 이내이며 **명목 크래시 0% · $\alpha = 0.01\%$**에서도 Schema B를 엄격 지배함을 증명했다. 대조 플랜트(원격 AI 쿼터·쿨다운 라우팅)에서는 1비트 기억이 최선 0비트 대비 **28.0% 비용 절감**을 증명했고, 실전 읽기 전용 0-쓰기 단조 TTL 원장(`ProdLedger`)과 무서버 파일박스 **POSIX `link()` 묘비 프로토콜**($R \le 1$)을 공리 0으로 봉인했다.
4. **Layer 4 · 실운영 시스템 감사 사례(익명화)**: 기존 테스트·린트를 통과하던 2개 실운영 시스템에서 **실전 결함 12건(Critical 5건)**을 적발했다 — 실배포 바이너리 전체의 시스템 `libsqlite3.dylib` 링크, 열린 WAL 커넥션 6개 보유 중 멀티스레드 `fork()` 폴백, 그리고 이미 아카이브 완료된 비동기 워커 영수증이 후속 작업에 의해 덮어씌워진 디스크 포렌식 흔적까지 직접 포착했다.

---

## 1. 서론: 왜 테스트·린트·단방향 형식 검증만으로는 부족한가?

AI 코딩 에이전트가 시스템 코드의 대다수를 작성하게 되면서, 소프트웨어 신뢰의 병목은 코드 작성에서 **"사람이 줄 단위 리뷰 없이도 구조적 안전성과 비용을 어떻게 믿을 수 있는가"**로 이동했다. 로컬 데몬과 비동기 워커를 운영할 때 테스트·엄격 린트·단위 Kani 검증을 모두 통과한 코드에서도 네 가지 결함이 반복된다:
1. 크래시–재개 시 외부 부수효과 이중 실행($C = 2$);
2. 외부에 `Ok`를 보고한 뒤 전원 차단으로 영수증이 롤백되어 복구 시 격리로 찍히는 원장 분열(Split-Brain);
3. 과도한 `assume`이나 얕은 전개 깊이로 인한 검증 공허 통과(vacuity);
4. 추상 모델과 실제 OS/라이브러리 사이의 스펙 괴리(Apple `libsqlite3.dylib`, `launchd` PID 1 입양 등).

이를 해결하기 위해 우리는 실패 모드를 하나씩 열거하는 블랙리스트를 버리고, **$\mathcal{G}$-first 화이트리스트 연역 ↔ 실제 하드웨어 반증·실측 ↔ 실측치 역주입 무한 지평 증명 ↔ 실운영 코드 감사**의 4계층 양방향 폐루프를 구축했다.

```mermaid
flowchart TD
    L1["Layer 1 · G_macOS 단일 요청 계약 연역 (nlc-v02, 2,268줄 Lean 4)\n18개 0공리 정리 · 6/6 오류 주입 거부\nU4⇒EA6 · 2단계 Lock-Before-Read · 비대칭 F_FULLFSYNC · Split-Brain 금지"]
    L2["Layer 2 · Rust/Kani 접지 & macOS APFS 실측 (ref-impl, 3,905줄 Rust)\nnlc-core (unsafe 금지 · Kani 6/6 · 21/21 cover · SpecBisim)\nnlc-macos-ref (strict_vfs · tree.lock · 12종 결함 주입 × 15 = 180/180)\n실측 APFS c_fsync/c_cache = 41~66배"]
    L3["Layer 3 · 실측치 역주입 다중 요청 Primal-Dual & 무서버 펜싱 (nlc-v03)\nT4v3 (ε-slack + Dual + α-BWC) · APFS 갭 ≤ 71 µs (< 0.28%) · 쿼터 1비트 -28.0%\nProdLedger (0-쓰기 단조 TTL + EBUSY 배압) · POSIX link() 묘비 (R ≤ 1)"]
    L4["Layer 4 · 실운영 시스템 감사 (익명화 사례)\n로컬 Rust 감독 데몬 8건 (Critical 3) + 파일박스 비동기 워커 4건 (Critical 2)\n실운영 아카이브 영수증 덮어쓰기 디스크 포렌식 포착"]

    L1 -->|"코어·셸 정제 & 공리 반증 시험"| L2
    L2 -->|"숨은 OS 함정 피드백"| L1
    L2 -->|"실측 APFS 지연 & 물리 규약 6종 역주입"| L3
    L3 -.->|"도출된 계약(G_macOS · 6대 규약 · G_mailbox) 적용"| L4
```

---

## 2. Layer 1: $\mathcal{G}_{\mathrm{macOS}}$-First 계약 연역 ([`nlc-v02/`](../nlc-v02/))

### 2.1 공식 OS 사양 대조로 정교화한 $\mathcal{G}_{\mathrm{macOS}}$ 공리 카탈로그
1단계 국제 표준(POSIX.1)과 2단계 벤더 공식 계약(macOS `man 2`, 업스트림 SQLite 문서)을 실제 대조해 4가지 핵심 함정을 초기에 제거했다:
- **장애 도메인 이원화 (`D1` vs `D2`)**: `D1`(프로세스 크래시 — 커널 캐시·`flock` 생존)과 `D2`(OS 재부팅/전원 차단 — 캐시·`flock`·`/tmp`·기존 프로세스 전원 소멸)를 분리.
- **`G1` (SQLite WAL 내구성)**: `synchronous=FULL`만으로는 `F_FULLFSYNC`가 호출되지 않으며 `PRAGMA fullfsync=ON`(기본값 `OFF`)·`checkpoint_fullfsync=ON`이 필요하다. 게다가 Apple `/usr/lib/libsqlite3.dylib`는 `F_FULLFSYNC`를 `F_BARRIERFSYNC`로 치환하고, 업스트림 `os_unix.c`조차 실패 시 조용히 `fsync()`로 폴백한다.
- **`G2 + I-G2a~c` (`flock` 배타 + 호출측 불변식 3종)**: `flock(2)`은 프로세스가 아니라 열린 파일 기술(Open File Description)을 잠그므로, ① 매 시도 신규 `open()` + 스폰 직후 호스트 FD 즉시 `close()`, ② 락 파일 `unlink` 절대 금지, ③ 자식 진입 직후 `FD_CLOEXEC` 재설정(손자 누수 차단)이 필수다.
- **`G3` (`posix_spawn` `CleanReject`) & `G4` (`waitpid`) 격하**: POSIX.1은 `fork+exec` 폴백을 허용하므로 `CleanReject`는 XNU 단일 시스콜 계층 공리(`posix_spawnp` 배제)이며, 호스트 크래시 시 생존 자식은 `launchd`(PID 1)로 입양되어 `waitpid`가 `ECHILD`로 실패하므로 **크래시 복구에서 `G4`를 완전 제거**하고 `G2`(`flock`) + `G1`(자식 영속 마커)만으로 전이표를 닫았다.

### 2.2 3대 정리군 (18개 0공리 정리 · 6/6 오류 주입 거부)
`MacOSRecovery.lean`은 3가지 영속 WAL 스키마를 비교한다: **Schema A (2상태)**: `{unissued, terminal}`, **Schema B (3상태)**: `{unissued, issued, terminal}`(스폰 전 `issued` 기록 → 스폰 전/실행 중 크래시 별칭), **Schema C (4상태)**: `{unissued, intent, started, terminal}`(호스트 페이지 캐시 `intent` + 자식 `F_FULLFSYNC` `started`/`terminal`; `ref-impl`은 결정론적 `ENOENT` 거절을 `CleanFailed`로 추가 분리).
- **[`ReportLiveness.lean`](../nlc-v02/ReportLiveness.lean) (4개 정리)**: 효과 진행성 단독(`v01_realizable_without_ea6`)은 `EA6` 없이 성립하지만, 호출자 성공 보고(`U4`) + 거짓 성공 금지(`NoFalseOk`)를 넣는 순간 `EA6`(양성 영수증)이 수학적으로 필수(`u4_impossible_without_ea6`, `u4_realizable_with_ea6`, `u4_retry_nonvacuous`).
- **[`MacOSRecovery.lean`](../nlc-v02/MacOSRecovery.lean) (11개 정리)**:
  - WAL 선조회 후 `flock` 획득은 $C=2$ TOCTOU를 유발(`read_before_lock_toctou_unsafe`) → 2단계 Lock-Before-Read 강제.
  - 4상태 스키마 C에서 `Intent`는 페이지 캐시만 쓰고 `Started`·`Receipt`만 `F_FULLFSYNC`해도 XNU 기회적 백그라운드 플러시 포함 전 불변식 및 **전칭 무크래시 복구(`CrashFreeStar`)** 성립(`asymmetric_fsync_safe`, `pre_started_recovers_cleanly`, `receipt_fsync_survives_any_reboot`, `global_deadlock_free`, `host_only_crash_never_quarantines`).
  - `receiptFsync = false`는 외부 보고 직후 `D2` 재부팅 시 **`reportedOk = true ∧ quarantined = true` 원장 분열(Split-Brain)** 발생(`receipt_without_fsync_split_brain`, `no_split_brain_with_receipt_fsync`, 변조 `M5`/`M6` 거부).
  - 2상태 Schema A는 $C=2$ 붕괴(`schemaA_unsafe`), 3상태 Schema B는 스폰 전 크래시와 부작용 중 크래시가 별칭(`schemaB_prespawn_alias`)되어 불필요한 격리 비용 강제.
- **[`CostCrossover.lean`](../nlc-v02/CostCrossover.lean) (3개 정리)**: 3상태 B(`2*cFsync`)와 4상태 C(`2*cFsync + 1*cCache`) 비교에서 `2*cFsync`가 완전 소거되어, 스키마 C의 평시 추가 비용은 수십 µs의 `cCache` 1회뿐임을 증명(`nominal_crossover_iff`, `zero_nominal_bwc_crossover_iff`, `macos_bwc_reversal`).

---

## 3. Layer 2: Rust/Kani 접지와 macOS/APFS 물리 경계 6종 ([`ref-impl/`](../ref-impl/))

### 3.1 순수 코어 (`nlc-core`) & 기계적 Lean↔Rust 전수 동치 (`SpecBisim`)
- `nlc-core` (978줄, `#![forbid(unsafe_code)]`)는 `HostLockProof` 타입상태(락 없이 `plan_recovery` 호출 자체가 컴파일 불가)와 Fail-Closed PRAGMA 검증을 구현한다.
- **Kani CBMC 6/6 하네스 · 21/21 `kani::cover!` 통과**: 12스텝 유계 상태 머신 안전성·Split-Brain 금지뿐 아니라, `lean --run SpecBisim.lean`으로 추출한 Lean 정본 진리표(5상태 복구 + 25항목 전이)와 Rust 구현이 100% 일치함을 `kani_bisimulation_matches_lean_spec_table`로 전수 증명했다.

### 3.2 실제 macOS에서 포착·봉인한 6대 물리 경계 (`nlc-macos-ref`)
1. **`dladdr` 동일 이미지(`dli_fbase`) 번들 SQLite 검증**: 문자열 블랙리스트 대신 정적 번들 업스트림 SQLite 3.54.1 링크를 런타임 주소 비교로 기계적 보장.
2. **커스텀 fail-closed `"nlc_strict_fullfsync"` VFS ([`strict_vfs.rs`](../ref-impl/crates/nlc-macos-ref/src/strict_vfs.rs))**: 업스트림 `os_unix.c`의 조용한 `fsync()` 폴백과 부모 디렉터리 `fullSync=0` 누락을 원천 차단 — 공개 C ABI만으로 `"unix"` VFS를 감싸 `xSync`에서 직접 `fcntl(fd, F_FULLFSYNC, 0)`을 호출하고 실패 시 즉시 `SQLITE_IOERR_FSYNC`를 반환하며, 초기화 시 부모 디렉터리에도 Rust `File::sync_all()`(순수 `F_FULLFSYNC`)을 강제.
3. **커넥션 `drop` 후 스폰 + 호스트 `checkpoint_fullfsync=ON`**: `POSIX_SPAWN_CLOEXEC_DEFAULT`로 열린 WAL FD 누수 차단 및 자동 체크포인트 비플러시 구멍 봉인.
4. **다중 워커 WAL/DDL 초기화 경합 회피**: 읽기 선확인으로 불필요한 `PRAGMA journal_mode=WAL`·`CREATE TABLE` 쓰기 락을 생략하고, 모든 PRAGMA + `BEGIN IMMEDIATE`를 `SQLITE_BUSY` 유계 재시도 루프로 감싸 12-way 동시 경합에서 오격리 0건 달성.
5. **XNU `posix_spawn`(`fdcopy→fdexec`) 일시 락 유지 & 언와인드 안전 `Drop`**: 멀티스레드 병렬 테스트에서 포착된 XNU 일시 락 유지 현상을 해결하면서도, 패닉/언와인드 중 `Drop`이 생존 자식의 공유 `fileglob` 락을 벗기지 않도록 `Drop`은 `close(fd)`만 수행하고 확정된 비스폰 경로에서만 `guard.unlock_and_close()`를 호출.
6. **2차 `tree.lock` (FD 4) 고아 손자 감지기**: `I-G2c`(`FD_CLOEXEC`) 하에서 래퍼 단독 `SIGKILL` 후에도 손자가 워크스페이스를 수정 중인 상태를 `OrphanGrandchildRunning`으로 정확히 판별해 조기 `Quarantined` 보고 및 후속 보상 작업 충돌 차단.

### 3.3 결함 주입 & Mac Studio APFS 실측 지연
- **12종 실전 결함 주입 테스트** × **15회 연속 병렬 스트레스 = 180/180 통과** (`C = 2` 0건, 오격리 0건).
- **Mac Studio APFS 실측 (`nlc-macos-ref bench`, release, SQLite 3.54.1, `n=100`, 3회 범위)**:

| 측정 항목 | 설명 | 중앙값 (3회 범위) | p95 범위 |
| :--- | :--- | :---: | :---: |
| **`c_cache`** | `synchronous=NORMAL` `Intent` 커밋 | **45 ~ 93 µs** | 89 ~ 180 µs |
| **`c_fsync`** | `FULL` + `fullfsync=ON` + `checkpoint_fullfsync=ON` | **2,904 ~ 3,784 µs** | 4,006 ~ 5,078 µs |
| **`c_fsync / c_cache`** | 비대칭 플러시 비용 비율 | **40.7× ~ 66.0×** | — |
| **`c_flock`** | 신규 `open + flock(LOCK_EX\|LOCK_NB) + close` | **58 ~ 95 µs** | — |
| **`c_spawn_e2e`** | 전체 `posix_spawn` + 자식 장벽 2회 + 부수효과 + `waitpid` | **23,897 ~ 26,366 µs** | — |

---

## 4. Layer 3: 실측치 역주입 다중 요청 이론 & 무서버 펜싱 ([`nlc-v03/`](../nlc-v03/))

### 4.1 `T4v3` ($\epsilon$-slack Primal–Dual + $\alpha$-BWC) & 두 실전 플랜트 대조
- **[`T4v3Cert.lean`](../nlc-v03/T4v3Cert.lean) (10개 정리)**: `low ≤ high` $\epsilon$-slack 짧은 분모(`scale=1`), Lean 내부 무한 지평 $\alpha$-BWC 지배(`bwc_dominates`), 그리고 전체 세계 상태 $W$ 위의 이중 잠재함수 $V : W \to \mathbb{N}$로 임의 메모리 타입 `M`(무한 이력 및 잠재 레짐 완전 관측 포함)의 모든 적법 결정론적 정책을 하계 짓는 **완전 상태(전지적) MDP 완화 Dual 하한**(`dual_lower_bound`, `primal_dual_gap`)을 공리 0으로 구축.
- **[`MultiReqMacOS.lean`](../nlc-v03/MultiReqMacOS.lean) (APFS 실측 플랜트 · 6개 정리 · `M1`–`M3`)**: 실측 지연(`cCache=93`, `cFsync=3784`, `cFlock=95`, `cSpawnBase=18420`, `cQuar=1000000` µs) 탑재 결과:
  - 3상태 Schema B: 명목 `[28,527, 28,528] µs` / 최악 `1,003,879 µs`;
  - 4상태 Schema C: 명목 `[26,176, 26,177] µs` / 최악 `26,364 µs` (**최악 38.1× 절감**);
  - 전역 무한 메모리 Dual 하한 **`g* = 26,106 µs`** → 0비트 Schema C가 최적해 대비 **`71 µs` (< 0.28%)** 이내;
  - **명목 크래시 0%**에서도 오염률 **$\alpha = 1/10000$ ($0.01\%$)**에서 Schema C가 B를 무한 지평 엄격 지배.
- **[`QuotaCooldownPlant.lean`](../nlc-v03/QuotaCooldownPlant.lean) (대조 플랜트: 원격 AI 쿼터·쿨다운 라우팅 · 6개 정리 · `M8`)**: 정상 원격 `1s` · 타임아웃 `20s` · 폴백 `5s`(관측 잡음 90%/80%) 환경에서는 0비트 최선이 `5.00s`인 반면 **1비트 제어기(`3.60s`)가 28.0% 비용을 절감**(전지적 하한 `g* = 2.33s` 대비 갭 `≤ 1.27s`).

### 4.2 실전 다중 요청 원장(`ProdLedger`) & 무서버 POSIX `link()` 묘비 프로토콜
- **[`SlidingWindowU3.lean`](../nlc-v03/SlidingWindowU3.lean) (6개 정리 · `M4`/`M12`)**:
  - 순수 슬라이딩 윈도우는 `< K` 충분 vs `= K` 불가능($C=2$)이며, 흔한 LRU는 읽기 조회마다 WAL 쓰기를 유발한다.
  - 실전 SQLite 구조인 **`ProdLedger` (비퇴거 `pinned` 활성/격리 테이블 + 읽기 전용 0-쓰기 단조 TTL `closed` 테이블 + 상한 `K_max` Fail-Closed `EBUSY` 배압)**에서 모든 `K_max`·`ttl`에 대해 `C ≤ 1` 안전성(`prod_ledger_readonly_ttl_safe`, `prod_ledger_pinned_active_never_reexecutes`, `prod_ledger_backpressure_never_evicts_unexpired`)과 배압 해제 강제 퇴거 시 지연 0에서도 즉시 `C = 2`가 터지는 반례(`prod_ledger_force_evict_unsafe`)를 증명.
- **[`MailboxFencing.lean`](../nlc-v03/MailboxFencing.lean) (6개 정리 · `M5`–`M7`)**:
  - 네트워크 비동기 워커에서는 독립 실패 도메인과 VM 슬립 때문에 로컬 `flock` 대칭이 불가능하며, 수용측 단조 에포크 펜싱(`acceptorMaxEpoch ≤ msg.epoch`)이 다중 쓰기 가변 리소스에서도 구 에포크 덮어쓰기를 영구 차단한다.
  - 상시 펜스 서버가 없는 파일박스 환경에서는 덮어쓰기를 허용하는 `rename()` 대신, 에포크별 슬롯 `receipts/<task_id>.e<epoch>.yaml`에 커널 수준 덮어쓰기 금지 **`link()` (`EEXIST`) 묘비 프로토콜**을 적용해 전 에포크 단일 승자($R \le 1$) 및 영수증 불변성을 증명(`link_tombstone_single_winner`, `link_receipt_never_overwritten`, `M7` 거부).

---

## 5. Layer 4: 실운영 시스템 감사 사례 (익명화)

도출된 $\mathcal{G}_{\mathrm{macOS}}$ · 6대 물리 경계 · $\mathcal{G}_{\mathrm{mailbox}}$를 기존 테스트·린트를 통과하던 2개의 실운영 시스템에 읽기 전용 대조한 결과 **실전 결함 12건(Critical 5건 · High 4건 · Med/Low 3건)**이 적발됐다:

| 익명화 대상 | 심각도 | 적발된 실전 결함 & 위반 계약 |
| :--- | :---: | :--- |
| **로컬 Rust 프로세스 감독 데몬** (8건) | Critical | `otool -L` 확인 결과 실배포 바이너리 전체가 Apple `/usr/lib/libsqlite3.dylib`에 링크 (`G1-boot` 위반) |
| | Critical | 전체 8개 SQLite WAL DB가 `synchronous=NORMAL`, `fullfsync=OFF`로 운영 (`G1-boot` 위반) |
| | Critical | 열린 WAL 커넥션 6개를 보유한 멀티스레드 데몬에서 `.pre_exec(setsid)` 호출 → `posix_spawn` 해제 및 `fork()` 강제 폴백 (`G3`/경계 #3 위반) |
| | High (3) | `BEGIN DEFERRED` + `SQLITE_BUSY` 재시도 0건, 부모 디렉터리 `fsync` 누락/Check-Then-Act TOCTOU, `kill(daemon_pid, 0)` 리스 회수(`launchd` 입양 충돌) |
| | Med/Low (2) | 결정론적 `ENOENT` 스폰 실패와 런타임 오류 혼재(및 원장 갱신 오류 무시), 핫패스 무조건 WAL/DDL 경합(경계 #4 위반) |
| **파일 기반 비동기 워커 메일박스** (4건) | Critical | 단조 펜싱 부재 + `rename()` 덮어쓰기 → **이미 아카이브된 이전 패킷의 영수증이 후속 작업 결과로 덮어씌워진 실운영 흔적 디스크 포착** |
| | Critical | 만료 패킷이 `inbox/`에 방치되어 반복 기상·실행 루프 유발 |
| | High (1) | 발행·아카이브·원격 파일 쓰기 경로의 부모 디렉터리 `fsync` 누락 |
| | Med (1) | 아카이브 중복 검사에서 `*.expired.yaml` 미인식(만료 격리 배포 시 $C \le 1$ 위반 중복 재발행 함정) |

또한 실전 배포 시 반드시 묶어야 할 3가지 결합 제약(① `fullfsync=ON` 적용 시 쓰기 락 41–66배 증가 → `BEGIN IMMEDIATE` + 재시도 동시 배포 필수, ② XNU `POSIX_SPAWN_SETSID`는 `file_actions` 이후 실행 → PTY CTTY용 `ioctl(TIOCSCTTY)` 명시 호출, ③ `*.expired.yaml` 격리 시 아카이브 중복 검사 동시 패치)까지 도출됐다.

---

## 6. 잔여 TCB, 재현성, 그리고 결론

- **잔여 TCB (투명한 경계 분리)**: 순수 결정 코어(`nlc-core`)는 `SpecBisim` + Kani로 Lean 명세와 전수 동치가 닫혔으나, 초박형 `unsafe` 시스콜 셸(`sys.rs`, `strict_vfs.rs`)과 SQLite C 엔진 자체는 전체 AST 정제 대신 12종 결함 주입으로 검증된다. 또한 실제 하드웨어 강제 전원 차단(SSD 컨트롤러의 `F_FULLFSYNC` 준수)과 `ProdLedger`의 단일 호스트 단조 시계 전제는 잔여 물리 TCB다.
- **독립 재현**: 저장소 루트에서 `./nlc-v02/verify.sh` (18/18 0공리, 6/6 오류 주입), `./nlc-v03/verify.sh` (본 논문 Layer 3의 5개 모듈 34정리 + `SpecBisim` 2정리 = 총 36정리 · 9변이 `M1–M8, M12`와 동반 Paper 1의 44정리 · 6변이 `M9–M11, M13–M15`를 합친 공용 스위트 80/80 0공리, 15/15 오류 주입, Lean 4.16.0 & 4.33.1), `(cd ref-impl && cargo test && cargo kani -p nlc-core)`로 전 계층을 그대로 재현할 수 있다.
