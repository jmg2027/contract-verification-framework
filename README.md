# Contract Verification Framework

> **AI가 코드를 작성하는 시대에, 사람이 줄 단위 코드 리뷰 없이도 시스템의 안전성과 비용을 어떻게 믿을 수 있는가?**
>
> **Lean 4 0공리 형식 증명 (484개 정리)** ↔ **Rust / Kani CBMC 순수 코어 (6개 하네스 · 전이표 전수 동치)** ↔ **실제 macOS APFS/SQLite/XNU 결함 주입 (12종 · `nlc_strict_fullfsync` VFS · `tree.lock` 고아 손자 가드)** ↔ **다중 요청 Primal–Dual 비용·펜싱·닫힌 루프·확률 Moore 정확 무리수 전역 하한($W_{\text{obliv}}^* \ge 2\sqrt{3}-1 \approx 2.46410$)·일반 $\gamma$ 상전이 이론**을 하나의 양방향 폐루프로 연결한 계약 우선(Contract-First) 검증 프레임워크입니다.

---

## 1. 원래 문제의식: 왜 테스트와 린트만으로는 부족했는가?

AI 코딩 에이전트가 대부분의 코드를 작성하는 로컬 시스템(Rust 데몬, OS 프로세스 생성·회수, 디스크 원장, 비동기 원격 워커 등)을 1인 오너가 운영하다 보면, **단위 테스트·엄격한 린트(`unwrap` 금지 등)·일부 함수 단위 포멀 검증(Kani)을 모두 통과한 코드**에서도 비슷한 구조적 결함이 반복적으로 튀어나옵니다:

1. **크래시·재개 시 외부 부수효과 중복 실행 ($C = 2$)**: 프로세스를 띄운 직후 데몬이 죽고 재기동했을 때, 이전 자식이 아직 살아 있거나 이미 실행했는데도 다시 실행해 버리는 문제.
2. **거짓 성공 보고 (`False Ok`)**: 실제로는 정리나 실행이 확정되지 않았는데 호출자에게 `Ok`를 반환하는 문제.
3. **유한 검증의 공허 통과 (Vacuity / Depth Truncation)**: 탐색 깊이나 `assume` 조건이 좁아서 진짜 위험 경로에 도달하지도 못했는데 검증기가 `PASS`를 찍는 문제.
4. **추상 모델과 실제 OS/스토리지의 괴리**: 모델에서는 "디스크에 안전하게 썼다"고 가정했는데, 실제 OS 라이브러리나 커널이 조용히 플러시를 약화시키거나 락을 다르게 처리하는 문제.

이 프로젝트의 출발점은 단순합니다:
> **"사람은 구현 1,000줄을 리뷰하지 않는다. 사람은 1페이지짜리 계약(불변식)만 승인하고, 그 계약이 추상 수학부터 실제 OS 시스콜까지 깨지지 않음을 기계로 증명·반증한다."**

---

## 2. 전체 논리 전개 (5막 스토리)

이 저장소의 폴더들은 우연히 모인 파일이 아니라, **이전 단계에서 부딪힌 질문이 다음 단계를 논리적으로 강제하며** 5단계로 전개된 결과물입니다.

```mermaid
flowchart TD
    A1["1막 · 원형 이론 (RollingMemory_v2)\n제한 기억 b비트 제어기 & 계약 실현 가능성\nLean 4 386개 정리 · 공리 0"]
    A2["2막 · 방법론 전환 & OS 계약 연역 (nlc-v02)\n'실패 열거' → '공식 인터페이스 약속(G-first) 연역'\nU4 보고 진행성 · Lock-Before-Read · 비대칭 F_FULLFSYNC\nLean 4 18개 정리 · 공리 0 · 오류 주입 6/6"]
    A3["3막 · 실제 macOS 접지 & 실측 (ref-impl)\nRust 순수 코어(Kani 6/6) + 번들 SQLite · 커스텀 strict VFS · tree.lock\n12종 SIGKILL/고아 손자/VFS 폴백 차단 결함 주입 · APFS 실측(41~66배)"]
    A4["4막 · 실측 피드백 → 다중 요청·확률 정확 하한(2√3-1)·γ 상전이 통합 이론 (nlc-v03)\nT4v3 (ε-slack + Dual + α-BWC) · SpecBisim · Track 3 닫힌 루프 · Track 1 정확 무리수 하한 2√3-1 ≤ W* ≤ 557/225 & γ 상전이\nAPFS(갭 ≤ 71 µs) · 쿼터(1비트 28% 절감) · U3 실전 원장(TTL+EBUSY) · POSIX link() · 2차 Taylor Model + ℤ[√3] 국소 대수\nLean 4 80개 정리 · 공리 0 · 의미론적 오류 주입 15/15"]
    A5["5막 · 실제 운영 코드 감사 검증\n연역한 규약을 실제 로컬 데몬 & 파일박스 비동기 워커에 적용\n→ 시스템 libsqlite3 치환, 멀티스레드 fork(), 미펜싱 영수증 덮어쓰기 등 실전 결함 12건 적발"]

    A1 -->|"질문: '호출자 보고(U4)'와 실제 OS를 넣으면?"| A2
    A2 -->|"질문: 공리 G가 실제 macOS/APFS에서 진짜 성립하나?"| A3
    A3 -->|"피드백: 실측 APFS 비용 & 물리 경계 6종 역주입"| A4
    A2 -.-> A5
    A3 -.-> A5
    A4 -.-> A5
```

### 1막. 제한 기억과 계약 실현 가능성 — [`RollingMemory_v2/`](RollingMemory_v2/) *(386개 Lean 정리 · 공리 0)*
가장 근본적인 질문부터 시작했습니다:
- *"기억 용량이 $b$비트로 제한된 제어기가 불완전한 관측과 비용(명목 평균 $E$, 최악 장기 평균 $W$, 혼합 강건성 $\mathrm{BWC}_\alpha$) 사이에서 무엇을 보존하고 무엇을 버려야 하는가?"*
- *"자연어 요구사항(중복 실행 금지 $C \le 1$, 진행성)이 실현 가능하려면 환경이 어떤 최소 공리(`EA1~EA4`)를 제공해야 하는가?"*

여기서 결정론적 Moore/Mealy 제어기의 2비트 파레토 경계, 평균-최악 압축기 공유 불가성, 쓰기-보존 한계, 범용 무한 지평 정책 검증기 `T4.certify`, 그리고 `NL2Contract v0.1`을 **Lean 4 386개 정리(공리 의존성 0)**로 증명했습니다.

### 2막. 방법론 전환: "실패 열거"에서 "$\mathcal{G}$-first 계약 연역"으로 — [`nlc-v02/`](nlc-v02/) *(18개 Lean 정리 · 공리 0)*
1막을 현실 시스템에 내리려 하자 두 가지 벽에 부딪혔습니다:
1. 발생 가능한 실패 모드를 경험적으로 하나씩 열거해 패치하면 **열거하지 않은 실패가 항상 남는 열린 목록 문제**가 생긴다.
2. `v0.1`은 "효과가 1회 발생했다(`Live_eff`)"만 요구하고 **"호출자에게 거짓 없이 성공을 보고했다(`U4`)"**는 뺐다.

그래서 관점을 완전히 뒤집었습니다:
> **POSIX · macOS `man 2` · 업스트림 SQLite 공식 사양이 명시적으로 약속하는 성질($\mathcal{G}_{\text{macOS}}$)만 공리로 채택하고, 약속하지 않은 모든 것은 적대적 비결정으로 둔 채 아키텍처를 연역한다.**

이 연역 과정에서 실제 OS 스펙의 함정들이 그대로 드러났습니다:
- **장애 도메인 이원화**: 프로세스 크래시(`D1`: 커널 캐시·`flock` 생존) vs 전원 차단/재부팅(`D2`: 캐시·`flock` 소멸).
- **Apple 시스템 `libsqlite3.dylib` 함정**: macOS 기본 SQLite는 `F_FULLFSYNC`를 `F_BARRIERFSYNC`로 치환하고, 업스트림조차 `PRAGMA fullfsync` 기본값이 `OFF`다.
- **`launchd` 입양에 의한 `waitpid` 무력화**: 호스트 크래시 후 재기동하면 살아남은 자식은 PID 1(`launchd`)로 입양되므로 `waitpid`는 크래시 복구 수단이 될 수 없다 → `flock` 생존 프로브(`G2`) + 자식 영속 표식(`G1`)만으로 전이표를 닫아야 한다.

이를 0공리 Lean 4로 증명해 4가지 핵심 결론을 얻었습니다:
1. **`U4`(보고 진행성)를 넣는 순간 양성 영수증 통지(`EA6`)가 수학적으로 필수**가 된다 ([`ReportLiveness.lean`](nlc-v02/ReportLiveness.lean)).
2. **WAL을 먼저 읽고 `flock`을 나중에 잡으면 `C = 2` TOCTOU**가 터지므로, 반드시 **2단계 Lock-Before-Read**가 필요하다 ([`MacOSRecovery.lean`](nlc-v02/MacOSRecovery.lean)).
3. **외부 보고 경로에서 `receiptFsync = false`는 원장 분열(Split-Brain: `reportedOk ∧ quarantined`)**을 일으키므로 `receiptFsync = true`는 비용 최적화가 아니라 일관성 필수 조건이다.
4. **비대칭 `F_FULLFSYNC` 배치**: 4상태 스키마 C(`Unissued → Intent → Started → Terminal`)에서 `Intent`는 페이지 캐시(`cCache`)만 쓰고 `Started`·`Receipt`만 `F_FULLFSYNC`(`cFsync`)해도 안전성·전칭 복구가 유지되어, 3상태 B 대비 `2*cFsync`가 완전 소거되고 추가 비용이 `cCache` 1회로 떨어진다 ([`CostCrossover.lean`](nlc-v02/CostCrossover.lean)).

### 3막. 실제 macOS에 내려서 부딪혀 보기 — [`ref-impl/`](ref-impl/) *(Rust · Kani Tier 3 · APFS 실측)*
이론이 공중에 뜨지 않도록 `nlc-v02`를 두 개의 독립 Rust 크레이트로 내려 실제 Mac Studio(APFS)에서 검증했습니다:
- **`nlc-core`** (`unsafe_code = "forbid"`): `HostLockProof` 타입상태(락 없이 복구 판단 함수 호출 자체가 컴파일 불가), Fail-Closed PRAGMA 검증, **Kani CBMC 6/6 하네스 (21/21 `kani::cover!` 도달 확인)**.
- **`nlc-macos-ref`** (`unsafe`는 [`sys.rs`](ref-impl/crates/nlc-macos-ref/src/sys.rs)와 [`strict_vfs.rs`](ref-impl/crates/nlc-macos-ref/src/strict_vfs.rs)에만 격리): `rusqlite(bundled)` 3.54.1 + `dladdr` 동일 바이너리 이미지 검증 + **커스텀 `"nlc_strict_fullfsync"` VFS**(`F_FULLFSYNC` 직접 호출, 실패 시 조용한 `fsync()` 폴백 없이 즉시 `SQLITE_IOERR_FSYNC` fail-closed) + `POSIX_SPAWN_CLOEXEC_DEFAULT` + 자식 `fstat(3/4)` inode 일치 검증 + **2차 `tree.lock`(fd 4) 고아 손자 감지기(`OrphanGrandchildRunning`)** + **12종 실제 `SIGKILL`/고아 손자/VFS 폴백 차단/12-way 동시 `SQLITE_BUSY` 결함 주입 테스트**.

**이론만으로는 절대 못 봤을 3가지 실전 발견**:
1. **APFS 실측 비율**: `c_cache` (`synchronous=NORMAL`) **45~93 µs** vs `c_fsync` (`F_FULLFSYNC`) **2.9~3.8 ms** → **41~66배 차이** 실증.
2. **다중 워커 WAL 초기화 경합 (물리 규약 #5)**: 이미 WAL·테이블이 존재하는데 매 커넥션마다 `PRAGMA journal_mode=WAL`·`CREATE TABLE`을 실행하면 동시 워커에서 실제 `SQLITE_BUSY`가 발생 → 읽기 선확인 + 전 PRAGMA 재시도 루프로 해결.
3. **macOS XNU `posix_spawn`(`fdcopy`→`fdexec`) 일시 락 유지 (물리 규약 #6)**: 멀티스레드 호스트에서 타 스레드가 `posix_spawn` 중이면 `O_CLOEXEC` 락 FD를 `close()`해도 수 ms간 커널 참조가 남는 현상을 병렬 테스트에서 포착 → `Drop`은 언와인드 안전을 위해 `close()`만 수행하고, 확정된 비스폰 해제 경로에서만 명시적 `guard.unlock_and_close()`(`flock(LOCK_UN)`)를 호출하도록 분리.

### 4막. 실측치를 이론에 역주입 & 다중 요청·상전이·정확 무리수 하한 확장 — [`nlc-v03/`](nlc-v03/) *(80개 Lean 정리 · 공리 0)*
3막의 실측치와 운영 환경의 비동기 요구를 다시 0공리 Lean 4로 끌어올렸습니다:
- **`T4v3` 범용 검증기 ([`T4v3Cert.lean`](nlc-v03/T4v3Cert.lean))**: `v2`의 13자리 분모 폭발을 **$\epsilon$-slack 짧은 분모**로 해결하고, **Lean 내부 $\alpha$-BWC 무한 지평 지배**와 **전역 Bellman/LP Dual 하한 (임의 메모리 타입 `M`에 대한 최적성 갭)**을 증명.
- **Mac Studio APFS 다중 요청 인증 ([`MultiReqMacOS.lean`](nlc-v03/MultiReqMacOS.lean))**: 실측치 탑재 결과 0비트 Schema C가 전지적 무한 메모리 하한(`26,106 µs`) 대비 **`71 µs`(< 0.28%)** 이내이며, **명목 크래시 0%에서도 0.01% 오염률**에서 Schema B를 무한 지평 엄격 지배.
- **기억력 트레이드오프 실전 플랜트 ([`QuotaCooldownPlant.lean`](nlc-v03/QuotaCooldownPlant.lean))**: 원격 AI 모델 쿼터 소진·쿨다운 라우팅(1s vs 20s 타임아웃 vs 5s 폴백)에서 **1비트 RollingMemory(`3.60 s`)가 최선 0비트 정책(`5.00 s`) 대비 비용 28.0% 절감**을 증명.
- **`U3` 슬라이딩 윈도우 & 실전 다중 요청 원장 ([`SlidingWindowU3.lean`](nlc-v03/SlidingWindowU3.lean), 6개 정리 · M4/M12 거부)**:
  - 순수 슬라이딩 윈도우의 `< K` 충분성 vs `= K` 불가능성(모든 `K`에서 `C = 2` 반례)에 더해, 실전 SQLite 다중 요청 원장(`ProdLedger`: **비퇴거 `pinned` 활성/격리 테이블 + 읽기 전용 0-쓰기 단조 TTL `closed` 테이블 + 상한 `K_max` Fail-Closed `EBUSY` 배압**)의 `C ≤ 1` 안전성과, 배압을 끄고 강제 퇴거할 때 지연 0에서도 즉시 `C = 2`가 터지는 반례를 공리 0으로 증명.
- **무서버 파일박스 POSIX `link()` 묘비 프로토콜 ([`MailboxFencing.lean`](nlc-v03/MailboxFencing.lean))**: 로컬 `flock`과 달리 네트워크 비동기 워커에는 수용측 단조 에포크 펜싱이 필수이며, 상시 펜스 서버가 없는 파일 기반 메일박스에서는 `rename()`(덮어쓰기) 대신 `link()`(`EEXIST`) 묘비 경쟁으로 **전 에포크 단일 승자($R \le 1$) 및 영수증 불변성**이 성립함을 증명.
- **기계적 Lean ↔ Rust 전이표 전수 동치 ([`SpecBisim.lean`](nlc-v03/SpecBisim.lean))**: `lean --run SpecBisim.lean` 진리표를 `nlc-core`의 단위 테스트 및 Kani 하네스와 교차 검증해 명세-구현 번역 괴리를 닫음.
- **Track 3 닫힌 루프 동적 쓰기-보존 한계 ([`Track3ClosedLoop.lean`](nlc-v03/Track3ClosedLoop.lean))**: 모든 16개 결정론적 1비트 갱신 규칙을 무한 지평 마르코프 체인으로 완전 분류 — 1스텝 정적 착시(`keep` = `5/6`)가 닫힌 루프에서 `1/2`로 붕괴하며, **4개 패리티 계열 규칙만이 유일한 보존 상한 `(2/3, 5/6)`**, 2개 덮어쓰기 규칙이 `(1/2, 1)`(합 `≤ 3/2`), 나머지 10개 규칙이 `(1/2, 1/2)`로 붕괴함을 공리 0으로 증명.
- **Track 1 2비트 확률 Moore `W = 3` 자원 분리 정리 쌍 ([`Track1RandomPareto.lean`](nlc-v03/Track1RandomPareto.lean))**: `RollingMemory_v2/T1Random.md`의 미해결 `W = 3` 경계 문제를 완전히 해소 — **2층(독립 확률 갱신 ⊥ 독립 출력)**은 순수 `Nat` 반대부호 항등식(`q1Num + u00*d1 = q0Num + u01*d0`)에 의해 3주기(`0*`, `1*`, `(01)*`)만으로 **`W_obliv ≥ 3`** 및 **`W_obliv ≤ 3 ⇒ E ≥ 3`** 벽에 완전히 막히는 반면, **3층(결합 추첨 · 정본 Moore 표 분포)**은 6면 주사위 4표만으로 **적응적 적대자 상대로도 `W_adapt ≤ 59/21 ≈ 2.81 < 3`** (`E ≤ 67/27`), 5표 등화기로는 2조각 볼록 신념 잠재함수를 통해 **모든 비적응적 입력열에서 `W_obliv ≤ 557/225 ≈ 2.4756 << 3`** (`E ≤ 1477/600`)으로 `W = 3` 벽을 돌파함을 공리 0으로 증명.
  - **일반 비용 비율 $\gamma = \frac{u - a}{b - a}$ 완전 상전이 정리 ([`Track1GammaPhase.lean`](nlc-v03/Track1GammaPhase.lean), 5개 정리 · 공리 0 · M13 거부)**: 임의의 정수 비용 $a < u < b$에 대해 결정론 vs 확률 제어기의 정확한 상전이 지도를 공리 0으로 증명(비공식 $\gamma = 1/3$ 직관을 패리티 상태의 조건부 적중률 `75%`로 정밀 교정):
    - **결정론 2상태 Moore (전체 144개 표)**: **$\gamma \le 1/4$**이면 144개 전부 범용 폴백 $u$를 못 이김(`det_gamma_le_quarter_univ_optimal`); **$1/4 < \gamma < 3/8$**이면 **하이브리드(전용 1 + 범용 1) 패리티**가 순수 범용과 64개 순수 2전용 하한($(2a+b)/3$)을 **동시에 엄격 지배**(`det_hybrid_beats_universal_and_pure_spec`); $\gamma > 3/8$에서 순수 2전용이 평시 우위.
    - **확률 3층 (`GenJointDist`) 자원 분리**: 2표 혼합 `(D-1)·OverwriteUniv + 1·KeepSpec`은 **모든 $\gamma > 0$**(결정론 144개 전부가 $u$에 막히는 $\gamma \le 1/4$ 포함!)에서 $E < u$로 **결정론 $1/4$ 벽을 돌파**(`rand_shatters_det_quarter_wall`); **$\gamma \ge 1/2$**이면 `elimUniv`가 모든 입력열에서 비용 증가 없이 `.univ`를 완전 퇴출(`rand_gamma_ge_half_univ_eliminated`); **$0 < \gamma < 1/2$**이면 3경로+1비트 혼합이 $E < u$와 **적응적 최악 $W_{\text{adapt}} < (a+b)/2$**를 동시 달성(`rand_gamma_lt_half_all_three_routes_active`).
  - **전역 비볼록 정확 무리수 하한 $2\sqrt{3} - 1$ 완전 마감 ([`Track1RandomLowerBound.lean`](nlc-v03/Track1RandomLowerBound.lean) · [`Track1LowerBoundCert.lean`](nlc-v03/Track1LowerBoundCert.lean) · [`Track1ExactLowerBound.lean`](nlc-v03/Track1ExactLowerBound.lean) · [`Track1ExactCert.lean`](nlc-v03/Track1ExactCert.lean) + `Track1ExactCert1..5.lean`, 총 28개 정리 · 공리 0 · `M11`/`M14`/`M15` 거부)**:
    - 불완전 기억(imperfect recall) 행동전략의 비볼록성(Kuhn 정리 붕괴, `0.024` 쌍대 갭)과 방향 반전 아핀 사상의 비-Sturmian 주기(`0011`)를 돌파해, 1차 아핀 산술(`SAa`) 기준선($12/5 = 2.40$, 1,277리프)에서 나아가 **정확 무리수 전역 하한 $2\sqrt{3}-1 \approx 2.4641016\ldots$을 `Real`/`Mathlib` 없이 순수 `Nat` 등식 `12·den² ≤ (cost + den)²`으로 Lean 4 0공리 완전 증명**:
      - **국소 $\mathbb{Z}[\sqrt{3}]$ 정확 대수 (`local_box_exact_sound`)**: 극소점 $p^* = (0, \frac{3-\sqrt{3}}{2}, 1-\frac{1}{\sqrt{3}}, \frac{3-\sqrt{3}}{2})$ 근방 $B_{\mathrm{loc}}(1/128)$ 위에서 $\mathbb{Z}[\sqrt{3}]$ 평행이동 좌표와 9개 커널 `rfl` 다항식 양수성 증명서(`polyPosOnBox_sound`) + 정확한 0-편향 사이클 조합 $F_A..F_D$로 잔여 곡률을 해석적으로 완전 마감.
      - **외부 2차 Taylor Model (`Tm2`, 4×4 헤시안 + `loSep`) + 1차 AA 하이브리드 B&B (`verifyLeafTm2_sound`, `verifyExactTree_sound`)**: 외부 $\mathcal{F} \setminus B_{\mathrm{loc}}(1/128)$을 엄격히 $2\sqrt{3}-1$ 위인 유리수 `3027889 / 1228800 ≈ 2.4641024`(`M14`: 1 ULP 아래 `3027888` 변조 거부)에서 **외부 1,603리프(AA 702 + Lf01 1 + 2차 TM2 900) + 국소 $\mathbb{Z}[\sqrt{3}]$ 3리프 + 대칭 가지치기 333리프**(5개 병렬 파트 + 메인, 총 326개 `rfl` 청크, 225 KB)로 닫음(`M15`: TM2 부호 플래그 변조 거부).
      - **최종 봉인**: **`tier3_exact_2sqrt3_minus_1_lower_bound`** ($\forall d \in \Delta^{63},\; W_{\text{obliv}}(d) \ge 2\sqrt{3}-1$ on $\Sigma_6$) 및 **`tier3_exact_pareto_sandwich`** (**$2\sqrt{3}-1 \approx 2.46410 \le W_{\text{obliv}}^* \le 557/225 \approx 2.47556$**, 하한 갭 `0.0000` 완전 소멸).

### 5막. 실제 운영 시스템 감사로 가치 입증 (익명화 사례)
이론과 참조 구현에서 도출한 6대 물리 규약과 $\mathcal{G}_{\text{mailbox}}$ 공리를 실제 운영 중인 로컬 Rust 데몬과 파일 기반 비동기 워커에 대조하자, **테스트를 통과하던 실운영 코드에서 Critical/High 결함 12건**이 즉시 적발됐습니다:
- 실배포 바이너리 전체가 `bundled` 없이 macOS `/usr/lib/libsqlite3.dylib`에 링크되어 있었고, 8개 WAL DB 전부 `fullfsync=OFF` 상태.
- 열린 SQLite WAL 커넥션 6개를 쥔 멀티스레드 데몬에서 `.pre_exec(setsid)`를 호출해 `posix_spawn`이 꺼지고 `fork()`로 강제 폴백 중.
- `BEGIN DEFERRED` 읽기→쓰기 승격과 `SQLITE_BUSY` 재시도 부재, 데몬 PID 기반 리스 회수(`launchd` 입양 충돌).
- 파일 기반 비동기 워커에서 단조 펜싱과 `link()` 없이 `rename()`을 사용해 **이미 아카이브 완료된 이전 패킷의 영수증 파일에 후속 작업 결과가 덮어씌워진 실운영 흔적**까지 디스크에서 직접 확인.

---

## 3. 저장소 구조

| 디렉토리 / 파일 | 역할 | 핵심 검증 결과 |
| :--- | :--- | :--- |
| [`paper/`](paper/) | 학술 논문 3부작 (영문 LaTeX `.tex`/`.bib` + 한국어 학술판 `.md`) | Paper 1 (1비트 확률 Moore $2\sqrt{3}-1$ · $\gamma$ 상전이), Paper 2 ($\mathcal{G}$-first OS 계약 연역 ↔ APFS/Kani/실운영 감사), Paper 3 (제한 기억 5대 기초 기둥 · `RollingMemory_v2` 386정리 + `T4v3`) |
| [`REPORT.md`](REPORT.md) | 무맥락 외부 리뷰어용 종합 기술 리포트 (v1.7 Public) | 기호 정의 · 증명 경계 · 자가 식별 Attack Surface 완비 |
| [`RollingMemory_v2/`](RollingMemory_v2/) | Layer 0 원형 이론 (`RollingMemory`, `T4.certify`, `NL2Contract v0.1`) | Lean 4.16.0 & 4.33.1 **386/386 공리 0** |
| [`nlc-v02/`](nlc-v02/) | Layer 1 macOS 계약 연역 (`U4`, Lock-Before-Read, Split-Brain 금지, 전칭 복구) | Lean 4.16.0 & 4.33.1 **18/18 공리 0**, 오류 주입 6/6 |
| [`ref-impl/`](ref-impl/) | Layer 2 Rust 참조 구현 (`nlc-core` + `nlc-macos-ref`) & APFS 벤치마크 | `clippy -D warnings` 0, **Kani 6/6 (21/21 cover)**, 12종 결함 주입 15/15 PASS |
| [`nlc-v03/`](nlc-v03/) | Layer 3 다중 요청·닫힌 루프·확률 정확 하한($2\sqrt{3}-1$)·$\gamma$ 상전이 이론 (18개 Lean 모듈: `T4v3`, APFS·쿼터 플랜트, `U3` 실전 원장, `link()` 묘비, `SpecBisim`, `Track3ClosedLoop`, `Track1RandomPareto`, `Track1RandomLowerBound`/`Cert`, `Track1GammaPhase`, `Track1ExactLowerBound`/`Cert1..5`/`Cert`) | Lean 4.16.0 & 4.33.1 **80/80 공리 0**, 의미론적 오류 주입 15/15 |

---

## 4. 1분 독립 재현 가이드

검증 기준 환경: macOS `aarch64-apple-darwin`, `Lean 4.16.0` & `Lean 4.33.1`, `rustc 1.99.1`, `cargo-kani 0.68.0` (`CBMC 6.11.0`).

```sh
# 1. Layer 1 (nlc-v02): Lean 4.16.0 & 4.33.1, 18/18 0공리, 6/6 오류 주입 거부
./nlc-v02/verify.sh

# 2. Layer 3 (nlc-v03): Lean 4.16.0 & 4.33.1, 80/80 0공리, SpecBisim 교차 검증, 15/15 의미론적 오류 주입 거부
./nlc-v03/verify.sh

# 3. Layer 2 (ref-impl): 포맷 · 엄격 린트 · 12종 macOS 결함 주입 테스트 · Kani Tier 3 (6/6 · 21/21 cover)
( cd ./ref-impl \
  && cargo fmt --all -- --check \
  && cargo clippy --all-targets -- -D warnings \
  && cargo test \
  && cargo kani -p nlc-core )

# 4. (선택) 실제 Mac Studio APFS 지연 실측 벤치마크
( cd ./ref-impl && cargo build --release -p nlc-macos-ref \
  && BENCH_DIR="$(mktemp -d)" \
  && ./target/release/nlc-macos-ref bench "$BENCH_DIR" 100 \
  && rm -rf "$BENCH_DIR" )
```

상세한 수학적 정식화, 잔여 TCB(Trusted Computing Base), 자가 식별 공격 포인트(Attack Surface), 외부 리뷰 포인트는 [`REPORT.md`](REPORT.md)를 참고하세요.
