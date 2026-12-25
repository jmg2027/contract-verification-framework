# 갈등하는 비트들: 출력 타이밍 경계, 명목·강건 압축기의 공유 불가성, 그리고 0공리 무한 지평 인증

> **영문 LaTeX 원고**: [`bits-under-conflict.tex`](bits-under-conflict.tex) · **참고문헌**: [`references-p3.bib`](references-p3.bib)
> **형식 증명 원천**: [`../RollingMemory_v2/`](../RollingMemory_v2/) (70개 모듈 · 386개 0공리 정리 · 8/8 변이 거부) · [`../nlc-v03/T4v3Cert.lean`](../nlc-v03/T4v3Cert.lean) (10개 정리) · [`../nlc-v03/QuotaCooldownPlant.lean`](../nlc-v03/QuotaCooldownPlant.lean) (6개 정리)
> **동반 논문 3부작**:
> - **Paper 1 (이론 마감)**: [`exact-moore-lower-bound-ko.md`](exact-moore-lower-bound-ko.md) — 1비트 확률 Moore 정확 무리수 전역 하한($2\sqrt{3}-1$), 자원 분리, 일반 비용 $\gamma$-상전이, 닫힌 루프 쓰기-보존 완전 분류
> - **Paper 2 (시스템 접지)**: [`g-first-os-verification-ko.md`](g-first-os-verification-ko.md) — $\mathcal{G}$-first macOS/APFS/SQLite/XNU 계약 연역, Rust/Kani 참조 구현, `SpecBisim`, 무서버 `link()` 묘비, 실운영 감사
> - **Paper 3 (본 논문 · 원형 이론)**: 제한 기억 $b$비트 제어기의 5대 기초 기둥(Track 1~4 + `NL2Contract v0.1`)과 `T4.certify` $\to$ `T4v3` 검증기 진화

---

## 초록

피드백 제어기나 프로토콜 감시기가 단 $b$비트의 제한된 롤링 기억(rolling memory)만 쓸 수 있을 때, **절대 안전성(zero-error safety)**, **평시 평균 효율($E$ 또는 $\mu$)**, **최악 강건성($W$)**, 그리고 **외부 효과 귀속(effect attribution)**이 같은 기억 공간을 놓고 정면으로 충돌하면 무엇을 보존하고 무엇을 버려야 하는가?

본 논문은 `RollingMemory_v2`(70개 Lean 4 모듈, **386개 공개 정리**, 8/8 의미론적 변이 거부)와 이를 확장한 `nlc-v03`의 `T4v3` 검증기(**10개 검증기 정리 + 6개 상관 장애 플랜트 정리**)를 **공리 0개**(`propext`, `Classical.choice`, `Quot.sound`, `sorry`, `native_decide`, Mathlib 전면 배제)로 Lean 4.16.0과 Lean 4.33.1 양쪽에서 완전 기계 검증한 기초 이론을 정리한다. 다섯 가지 핵심 결과는 다음과 같다:

1. **출력 타이밍 비트 경계 & 2비트 확률 파레토 (Track 1)**: 안전 비트 $d_t$와 1스텝 지연 신호 $x_{t-1}$이 결합된 벤치마크에서, 출력 타이밍을 사후 전이 Moore($\pi(m_{t+1})$)에서 Mealy($\pi(m_t, d_t, x_t)$)로 바꾸는 것만으로 최적 비용 `(1, 1)` 달성 임계치가 **3비트에서 1비트로 2비트 급감**한다. 2비트 Moore의 결정론적 파레토 경계는 일직선 위 세 점 $P_1=(7/3, 5)$, $P_2=(8/3, 4)$, $P_3=(3, 3)$으로 이루어져 어떤 선형 가중합 $(1-\alpha)E+\alpha W$도 중간점 $P_2$를 단독 선택할 수 없다. 또한 $S_4$ 대칭화($9^4 = 6{,}561$개 국소 튜플)와 상각 잠재함수로 **임의의 스텝별 확률 Moore 분포조차 명목 바닥 $7/3$을 뚫지 못함**을 증명하는 동시에, 확률적 출력 읽기가 열린 최악 예산 구간 $w \in (3, 5)$ 전체에서 모든 결정론 정책을 엄격 지배함(예: $Q=(23/9, 11/3)$이 $P_2=(8/3, 4)$의 두 좌표를 모두 엄격 우위)을 보인다.
2. **명목 vs 강건 압축기의 최소 공유 불가성 (Track 2)**: 최소 이진 비대칭 손실 게임($2 \times 2 \times 2 \times 2$)의 64개 전체 표에서, 명목 최적 갱신 규칙($\mu=2/3$, 필연적으로 $W \ge 5/3$)과 강건 최적 갱신 규칙($W=3/2$, 필연적으로 $\mu \ge 3/4$)은 **완전히 서로소**다. 단일 공유 압축기로 두 최적 읽기를 모두 지원하려면 **정확히 3개 코드(2개 불가)**가 필요하며, 4개의 이진 축(기억·행동·관측·환경) 중 어느 하나라도 크기 1로 줄이면 즉시 공유 가능성이 복원된다.
3. **상태 개수($H_0$) vs 사후 정보량($H_1$) 및 쓰기-보존 한계 (Track 3)**: 확률 $10^{-6}$(엔트로피 $H_1 \approx 2.14 \times 10^{-5}$비트) 또는 명목 확률 0인 필수 장애 비트라도 0오류 안전 구분을 위해 반드시 $|Q| \ge 2$($H_0 \ge 1$비트)를 강제한다. 결정론적 인코딩에서 상호정보량 $I(\text{history}; M) = H(M)$이 로그 없이 순수 대수적으로 일치하며, 일반 $K$-코드 1스텝 쓰기-보존 합은 $1 + \min(1, K \max_{y,x} p_{yx})$(공정 이진 $K=2$에서 $3/2$)로 제한되고, 완벽한 온라인 이전 상태 보존은 새 입력 쓰기 용량을 0으로 소멸시킨다(`retain_blocks_write`).
4. **비신뢰 외부 탐색 + 커널 내 0공리 무한 지평 인증 (`T4.certify` $\to$ `T4v3`, Track 4)**: $16^{64} 6^{16} \approx 10^{89}$ 크기의 정책 공간을 $O(s^2 e + l + p)$ 커널 검증으로 분리해 안전성·명목 $[g_-, g_+]$·최악 $[W_-, W_+]$·$1/(Qr)$ 수렴을 인증한다. 4비트 32상태 필터 사례에서 정밀 유리수 잠재함수가 **13자리 분모(`7,441,178,645,760`)**로 팽창하는 병목을 포착하고, `T4v3`에서 **$\epsilon$-slack 짧은 분모 + 커널 내 $\alpha$-BWC 지배 + 임의 메모리 정책 전체를 하한하는 전역 완전상태 Bellman/LP Dual 하한(`dual_lower_bound`)**으로 진화시켰다.
5. **관측과 효과 귀속의 분리 (`NL2Contract v0.1`)**: 무한 실행 스트림에서 중복 실행 금지($C(n) \le 1$)와 효과 진행성($\exists n, C(n)=1$)을 위한 약한 환경 가정 `EA1`~`EA4`의 $2^4=16$개 부분집합 전체를 완전 분류한다. 호출자 보고 진행성(`U4`)이 없을 때는 **양성 실행 영수증(`ackExec`)을 생략해도 실현 가능**함을 증명해(`weaker_witness`), `U4` 추가 시 `EA6`가 필수가 되는 동반 Paper 2와의 구조적 분기점을 정확히 규명한다.

---

## 1. 서론: 3부작 내 본 논문의 위치

임베디드 펌웨어 감시기, 하드웨어 아비터, 분산 슈퍼바이저, 제한 상태 AI 에이전트 제어기는 모두 무한한 과거 이력을 극소수의 비트 $b$로 압축해야 한다. 이 논문은 본 프레임워크 3부작의 **원형 이론(Layer 0)과 검증기 진화 축**을 담당한다:

```mermaid
flowchart LR
    P3["Paper 3 (본 논문)\nRollingMemory_v2 (386정리) + T4v3\n• Track 1: Moore/Mealy 2비트 경계 & 확률 7/3 바닥\n• Track 2: 명목/강건 압축기 최소 비공유(K=3)\n• Track 3: H0 vs H1 & 1스텝 쓰기-보존\n• Track 4: T4.certify → T4v3 Dual\n• NL2Contract v0.1: EA1~EA4 16부분집합"]
    P1["Paper 1 (이론 마감)\nTrack 1 & 3 미해결 경계 완전 마감\n• 닫힌 루프 16규칙 완전 분류\n• 일반 비용 γ 상평형도\n• W=3 경계 돌파 & 정확 무리수 하한 2√3-1"]
    P2["Paper 2 (시스템 접지)\nNL2Contract + T4v3 실전 OS 구현\n• U4 추가 → EA6 필수, Lock-Before-Read\n• Rust/Kani + macOS APFS 실측(41~66배)\n• T4v3 역주입(갭 71 µs) & 실운영 12결함 적발"]

    P3 -->|"W=3 경계 & 닫힌 루프 확장"| P1
    P3 -->|"U4 보고 진행성 & macOS/APFS 접지"| P2
```

---

## 2. 형식 모델과 비추이 호환성 실현 (`HistoryCompression`)

`RollingMemory_v2`의 핵심 모듈 `HistoryCompression`(10개 정리)은 먼저 비용 트레이드오프 이전의 **정확한 유한 상태 실현 가능성**을 정식화한다.

- **출력 타이밍 구분**:
  - **사후 전이 Moore ($\pi(m_{t+1})$)**: 현재 입력 $o_t$를 반영해 상태 $m_{t+1} = u(m_t, o_t)$를 갱신한 뒤, **갱신된 래치 $m_{t+1}$만으로** 현재 행동을 출력한다. 단일 래치가 "현재 행동 출력"과 "다음 턴 기억 전달"을 동시에 떠안는다.
  - **Mealy ($\pi(m_t, o_t)$)**: 갱신 전 상태 $m_t$와 현재 입력 $o_t$의 조합 논리로 즉시 출력하므로, 현재 행동과 다음 상태 저장이 분리된다.
- **비추이 호환성 정리 (`compatible_iff`, `controller_iff`)**: 무관 조건(don't-care)이 있는 명세에서 두 이력 $h_1, h_2$의 호환성은 반사적·대칭적이지만 **추이적(transitive)이지 않다**. 따라서 크기 $K$ 유한 상태 제어기의 존재 동치 조건은 Myhill–Nerode 동치 분할이 아니라 **호환성 그래프의 $K$-블록 닫힌 클릭 덮개(closed compatible cover)**이다. 1스텝 지연 부분문제(`Delay`, 안전 플래그 $d_t$ 제외 $(x_{t-1}, x_t)$ 추적)에서는 정확히 $K = 4$ 상태가 필요충분하며(`Delay.four_states_needed`, `Delay.four_states_work`), 여기에 이진 안전 플래그 $d_t \in \{0,1\}$을 곱하면 전체 안전+지연 벤치마크의 사후 전이 Moore 최적 상태 수 $2 \times 4 = 8$($b = 3$비트)이 도출된다.

---

## 3. Track 1: 출력 타이밍 비트 경계와 2비트 확률 파레토

### 3.1 안전+지연 벤치마크와 Moore vs Mealy 2비트 격차

매 스텝 입력 $(d_t, x_t) \in \{0,1\}^2$가 들어온다. $d_t = 1$이면 이미 실행된 요청이므로 재실행을 금지하고 확인 전용 행동을 취하며, $d_t = 0$이면 한 번 실행한다. 확인과 실행 모두 직전 신호 $x_{t-1}$을 겨냥해 세 경로 중 하나를 고른다:
- 전용 경로 $\mathsf{fast}_0, \mathsf{fast}_1$: 적중 비용 `1`, 오답 비용 `5`
- 범용 안전 경로 $\mathsf{univ}$: 입력과 무관하게 항상 비용 `3`

| 기억 비트 $b$ | 사후 전이 Moore $\pi(m_{t+1})$ | Mealy $\pi(m_t, d_t, x_t)$ | 핵심 Lean 정리 |
| :---: | :--- | :--- | :--- |
| **0비트** | 불가능 ($d_t=1$ 분리 불가) | $(E=3,\, W=3)$ | `Mealy.zero_floor`, `fallback_budget` |
| **1비트** | $(E=3,\, W=3)$ | **$(E=1,\, W=1)$** | `Mealy.every_request_cost_one` |
| **2비트** | 파레토 일직선: $P_1(\frac{7}{3}, 5)$, $P_2(\frac{8}{3}, 4)$, $P_3(3, 3)$ | **$(E=1,\, W=1)$** | `Delay.two_pareto`, `timing_boundary` |
| **3비트+** | $(E=1,\, W=1)$ ($2\times 4=8$코드) | $(E=1,\, W=1)$ | `Mealy.timing_boundary`, `Delay.four_states_work` |

출력 타이밍을 Moore에서 Mealy로 바꾸는 것만으로 최적 `(1, 1)` 달성 문턱이 **3비트 $\to$ 1비트**로 2비트 낮아지고, 2비트·20% 혼합($J_{1/5}$) 비용이 `43/15`에서 `1`로 떨어진다.

### 3.2 일직선 파레토와 선형 가중합의 맹점 (`T1Line`)

2비트 Moore의 세 결정론적 파레토 점은 정확히 일직선 위에 놓인다:
$$2 P_2 = 2\left(\frac{8}{3},\, 4\right) = \left(\frac{7}{3},\, 5\right) + (3,\, 3) = P_1 + P_3.$$
따라서 어떤 선형 가중합 $J_\alpha = (1-\alpha)E + \alpha W$도 중간점 $P_2$를 단독 최적으로 뽑아내지 못한다(`T1Line.all_weights`, `T1Line.never_unique`; $\alpha = 1/4$에서만 세 점이 모두 `3`으로 동점). $P_2$는 **(i) 경성 최악 제약 $W \le 4$**(`T1Line.capped_pair`) 또는 **(ii) 비선형 볼록 목적함수 $24E + W^2$**(세 점 점수 `81, 80, 81`, `T1Line.nonlinear_optimum`)에서만 유일 해로 활성화된다.

### 3.3 2비트 확률 Moore: 명목 바닥 $7/3$ vs 최악 구간 $(3, 5)$ 엄격 돌파

1. **확률 명목 바닥 $7/3$ (`RandomMoore.optimal_bill`, `sym_lower`, `Predictor.amortized`)**:
   - 매 스텝 독립적으로 유한 지지 확률 분포를 뽑아 2비트 Moore 표를 선택하더라도(일반 순서환/기댓값 공리 `Values`/`Size`/`Law`, 2진 유리수 인스턴스 `T1DScalar`/`T1Dyadic`), 명목 평균 비용은 절대 $7/3$ 아래로 내려가지 않는다(12배 정수 척도에서 $28r \le a$).
   - 증명 기법: 4개의 추첨 표 $(t_1,t_2,t_3,t_4)$와 각 치환 $\sigma \in S_4$의 앞 세 성분 $(t_\sigma, u_\sigma, v_\sigma) = (t_{\sigma(1)}, t_{\sigma(2)}, t_{\sigma(3)})$에 대해 치환합 부등식 $\sum_{\sigma \in S_4} 28\delta_{t_\sigma} \le \sum_{\sigma \in S_4}(B_{t_\sigma} L_0(u_\sigma, v_\sigma) + A_{t_\sigma} L_1(u_\sigma, v_\sigma))$을 $9^4 = 6{,}561$개 국소 계수 튜플 전수 커널 축약(`sym_lower`)으로 닫고 `Law.symmetrize`와 상각 잠재함수 $28\bar\delta + 2H(i) \le \bar\delta P(i) + 2\E[H(i')\mid i]$로 임의 지평에 확장한다.
2. **열린 구간 $w \in (3, 5)$의 엄격 확률 우위 (`Coins`)**:
   - 패리티 상태 갱신 $q' = x \land \neg q$를 고정하고, $q'=1$이면 $\mathsf{fast}_0$, $q'=0$이면 확률 $p$로 $\mathsf{fast}_1$ / $1-p$로 $\mathsf{fast}_0$를 출력하면 $E(p) = 3 - \frac{2}{3}p$, 최악 비용 $W(p) = \max(1+4p, 5-2p) \ge 11/3$이므로 $p \in [2/3, 1]$이 구간 $W \in [11/3, 5]$($Q \to R \to P_1$)을 덮는다.
     - **$p = 2/3$**: $(E, W) = (23/9, 11/3) \approx (2.556, 3.667)$, $J_{1/5} = 25/9$ — 결정론 중간점 $P_2 = (8/3, 4)$의 **두 좌표를 동시에 엄격 격파**(`Coins.improves_both`).
     - **$p = 3/4$**: $(E, W) = (5/2, 4)$, $J_{1/5} = 14/5$ — 같은 최악 예산 $W=4$에서 명목 비용 `1/6` 절감(`Coins.improves_at_four`).
     - **전체 구간 $w \in (3, 5)$ 실현 (`Coins.open_interval_realized`, `deterministic_impossible`)**: 같은 공유 패리티 전이 위에서 $w \in (3, 4)$에서는 범용 읽기($P_3$)와 $p = 3/4$($R$)를 스텝별 확률 보간($E \le 3-(w-3)/2$, $P_3$–$Q$ 보간 시 더 조밀)하고, $w \in [4, 5)$에서는 $p = 3/4$와 $p = 1$($P_1$)을 보간($E \le 5/2-(w-4)/6$)하여 모든 유리수 $w \in (3, 5)$에서 모든 결정론 정책을 엄격 지배한다. 단, 이는 기댓값 우위이며 경로별(pathwise) 보장은 아니다(`Coins.pathwise_counter`: all-0 입력 + all-true 동전 시 비용 $5n$).
   - *(연결)* 여기서 열려 있던 $W = 3$ 경계는 동반 Paper 1(`Track1RandomPareto`, `Track1ExactLowerBound`)에서 3층 결합 추첨의 $2\sqrt{3}-1 \le W_{\mathrm{obliv}}^* \le 557/225$로 완전 마감되었다.

---

## 4. Track 2: 명목 vs 강건 압축기의 최소 공유 불가성

"단일 잠재 상태 압축기 $u : Q \times X \to Q$를 학습한 뒤, 평시 읽기 헤드 $\pi_{\mathrm{nom}}$과 강건 읽기 헤드 $\pi_{\mathrm{rob}}$만 바꿔 끼울 수 있을까?" Track 2(25개 정리)는 가장 작은 이진 문제에서도 이것이 불가능함을 증명한다.

### 4.1 최소 비대칭 이진 게임 (`T2.Game`)

이전 신호 $p \in \{0,1\}$, 현재 관측 $x \in \{0,1\}$, 기억 코드 $q \in \{0,1\}$, 행동 $a \in \{0,1\}$에서 손실표는:
- 적중($a = p$): 비용 `0`
- 오답($a \ne p$): 비용 `2`, **단 딱 한 칸 $(p=0, x=1, a=1)$만 비용 `1`** (비대칭성 1칸 도입; 모든 오답이 `2`인 대칭 손실에서는 단일 갱신이 둘 다 최소화 — `T2.symmetric_min`).

### 4.2 완전 서로소성, 정확한 공유 코드 수 $K = 3$, 그리고 4축 최소성

24배 척도 Bellman 잠재함수($0 \le H, J \le 72$)로 64개 전체 표를 전수 인증한 결과(`T2.certified`, `T2.one_adversary`):

1. **서로소 정리 (`T2.no_shared_update`, `avg_gap`, `robust_gap`, `fixed_output`)**:
   - **명목 최적 갱신 4개**(`0100, 1000, 1101, 1110`, 예: $q' = x \land \neg q$): $\mu^* = 2/3$을 달성하지만, **어떤 읽기 표를 붙여도** 최악 비용이 $W \ge 5/3 > 3/2$(명목 최적 읽기 하에서는 $W \ge 2$).
   - **강건 최적 갱신 3개**(`0101, 1010, 1100`, 예: $q' = x$): $W^* = 3/2$를 달성하지만, **어떤 읽기 표를 붙여도** 명목 비용이 $\mu \ge 3/4 > 2/3$.
2. **정확한 최소 공유 코드 수 $= 3$ (`T2.binary_two_impossible`, `binary_three_codes`, `common_projection`, `product_caps`)**:
   - 2개 코드로는 절대 불가능하다. 반면 명목 최적과 강건 최적의 곱 갱신 $(q, r) \mapsto (x \land \neg q,\; x)$는 첫 갱신 이후 코드 `(1, 0)`에 절대 도달하지 않으므로, **3개 도달 코드(`00, 01, 11`)**와 좌표 사영만으로 두 최적 읽기를 모두 동시에 지원한다.
3. **4축 최소성 (`T2.Minimal`)**: 기억·행동·관측·환경 4개 이진 축 중 **어느 하나라도 크기 1로 줄이면** 공유 불가성이 사라지고 단일 공유 압축기가 존재한다(`singleton_memory`, `singleton_action`, `singleton_observation`, `singleton_environment`, `binary_failure`).

---

## 5. Track 3: 상태 개수($H_0$) vs 사후 정보량($H_1$) 및 쓰기-보존 한계

Track 3(15개 정리)는 정보 이론적 엔트로피 정규화가 유한 기억 제어에서 깨지는 지점과, 경성 코드 용량 $K = |Q|$의 쓰기-보존 보존 법칙을 증명한다:

1. **0오류 $H_0$ vs $H_1$ 분리 (`T3.hard_separation`, `mandatory_bit`)**: 필수 장애 비트 $d=1$의 확률이 $10^{-6}$($H_1 \approx 2.14 \times 10^{-5}$비트)이거나 명목 확률이 `0`(허용된 장애 경로)이라도, 0오류 안전 구분을 위해 반드시 $|Q| \ge 2$($H_0 \ge 1$비트)가 필요하다.
2. **로그 없는 대수적 $I(\text{history}; M) = H(M)$ (`T3.joint_history`, `information_terms`)**: 결정론적 인코딩에서는 상호정보량과 자기정보량의 가중 항 리스트가 대수적으로 완전히 일치해, 실수나 로그 없이도 임의의 척도 불변 점수 함수에 대해 항등식이 성립한다.
3. **일반 1스텝 쓰기-보존 부등식 (`T3.hit_cover`, `bounded_hits`, `write_preserve`, `perfect_requires`, `T3.stationary`, `T3.half_trade`, `T3.parity_point`)**:
   $$\Ppres + \Pwrite \;\le\; 1 + \Pr\bigl[(Y, X) \in \{(d(q), e(q)) : q \in Q\}\bigr] \;\le\; 1 + \min\bigl(1,\; K \max_{y,x} p_{yx}\bigr).$$
   독립 공정 이진 비트($p_{yx} = 1/4$)와 $K=2$에서 상한은 $3/2$이다. $(Y,X)$만 직접 부호화하는 1스텝 균등 인코더에서는 적중률이 반드시 $1/4$의 배수($(1/2, 1), (1, 1/2), (3/4, 3/4)$)로 나온다. 반면 온라인 갱신 $q' = U(q, x)$를 패리티의 정상 사전분포($(q, x_{t-1})$ 가중치 $(0,0)\mapsto 1/2, (0,1)\mapsto 1/6, (1,1)\mapsto 1/3$, 주변분포 $(x_{t-1}, x_t)$는 여전히 균등 $1/4$, `T3.stationary`) 위에서 **같은 사전분포로부터 1스텝** 평가하면 동일 상한 $3/2$(`T3.half_trade`)가 성립하며, 패리티가 $(2/3, 5/6)$(`parity_point`), 덮어쓰기가 $(1/2, 1)$에서 등호를 달성하고 `keep`($q'=q$)은 해당 1스텝에서 $(5/6, 1/2)$을 얻는다(완전 상관 $Y=X$에서는 $(1, 1)$ 가능 — `correlated`).
4. **온라인 무쓰기 정리 (`T3.retain_blocks_write`)**: 유한 코드 집합 $Q$에서 단일 읽기 $R$이 모든 입력에 대해 이전 코드를 완벽 복원($\forall q, x,\; R(U(q,x)) = q$)하면, $q \mapsto U(q,y)$가 전단사가 되어 $\forall q, x, y,\; U(q,x) = U(q,y)$ — 즉 새 입력 기록 용량이 정확히 `0`이 된다.
   - *(동반 Paper 1 연결)* 위 패리티 정상 사전분포 1스텝 비교에서 `keep`은 이전 코드 $q$의 사전 상관 덕분에 $x_{t-1}$ 보존률 $5/6$을 얻지만, 실제 닫힌 루프에서 `keep`을 영구 적용하면 자기 정상분포가 상수 상태로 붕괴해 보존률이 $5/6 \to 1/2$로 추락한다. 이 현상은 Paper 1(`Track3ClosedLoop.lean`)에서 16개 전체 규칙 마르코프 체인 분류로 완전 확장되었다.

---

## 6. Track 4: 비신뢰 외부 탐색 + 0공리 무한 지평 인증 (`T4.certify` $\to$ `T4v3`)

### 6.1 `T4.certify`와 4비트 32상태 필터의 13자리 분모 교훈

4비트만 되어도 결정론 정책 공간은 $16^{64} 6^{16} \approx 10^{89}$개로 폭증한다. `T4.certify`(13개 정리)는 탐색을 외부 비신뢰 솔버에 맡기고, Lean 커널에서는 잠재함수와 적대 주기를 받아 **$O(s^2 e + l + p)$**만에 다음을 인증한다:
- 경성 안전성(`T4.safety`), 명목 구간 $[g_-, g_+]$ (`T4.average`), 최악 상·하한 $[W_-, W_+]$ (`T4.worst_upper`, `T4.worst_lower`), $1/(Qr)$ 점근 수렴률(`T4.long_run`).

이를 **4비트 포화 카운터 필터**(`T4.Filter.report`: 16코드 = 3비트 카운터 + 1비트 $d$, 32 닫힌 루프 상태, 256전이, 8교란 원자 분모 80)에 적용한 결과:
- 명목 평균: $3{,}812{,}614{,}826{,}513 / 1{,}860{,}294{,}661{,}440 \approx 2.049468240$
- 최악 평균: $21/4 = 5.25$, 80/20 혼합: $\approx 2.689574592$
- **핵심 교훈**: 32상태 푸아송 방정식의 정확한 유리수 해를 정수로 통분하자 **13자리 스케일(`7,441,178,645,760`)**이 필요했고, 단일 정책 인증만 가능할 뿐 임의 메모리 경쟁자 대비 전역 하한이 없었다.

### 6.2 `T4v3` 진화: $\epsilon$-slack · $\alpha$-BWC 지배 · 전역 완전상태 Dual 하한

[`nlc-v03/T4v3Cert.lean`](../nlc-v03/T4v3Cert.lean)(10개 0공리 정리)은 두 병목을 모두 해결한다:
1. **$\epsilon$-slack 구간 잠재함수**: `low ≤ high` 완화로 13자리 분모를 완전히 제거(대부분 `scale = 1`).
2. **커널 내 무한 지평 $\alpha$-BWC 지배 (`bwc_dominates`)**: 두 정책의 인증된 $\BWC_\alpha$ 상·하한을 비교해 모든 충분 지평에서의 엄격 지배를 직접 증명.
3. **전역 완전상태 Bellman/LP Dual 하한 (`dual_lower_bound`, `primal_dual_gap`)**: 전체 세계 상태 $W$ 위의 잠재함수 $V : W \to \N$가 모든 합법 행동에 대해 $g^* + V(w) \le \mathrm{cost}(w,a) + \E[V(w')\mid w,a]$를 만족하면, **임의 메모리 타입 $M$을 쓰는 모든 도달-합법 결정론 피드백 정책의 장기 평균 비용이 $\ge g^*$**임을 증명한다(완전 관측 MDP 완화 하한).

**1비트 기억 효용 실증 (`QuotaCooldownPlant.lean`, 6개 정리)**: 원격 서비스(정상 `1s` / 스로틀 타임아웃 `20s`, 정상분포 $\pi = 1/3$, 관측 잡음 90%/80%)와 로컬 폴백(`5s`) 라우팅에서, `T4v3`는 **1비트 쿨다운 기억(`3.60s`)이 최선 0비트 정책(`5.00s`) 대비 비용을 `28.0%` 절감**하고, 완전상태 Dual 하한 $g^* = 7/3 \approx 2.33\text{s}$와의 최적성 갭을 0공리로 인증한다. *(macOS APFS 실측 플랜트 71 µs 갭은 동반 Paper 2 참고.)*

---

## 7. `NL2Contract v0.1`: 관측과 효과 귀속의 분리

`NL2Contract v0.1`(80개 0공리 정리)은 무한 실행 스트림 $u : \N \to \mathrm{Step}$ 위에서 **최대 1회 안전성($\forall n, C(n) \le 1$)**과 **효과 진행성($\exists n, C(n) = 1$)**을 위한 약한 환경 가정 4종을 정식화한다:
- `EA1`: 재시도 허가(clean-fail) 도착 시점($k$) 이전에 원본 효과가 발생하지 않음($t \le k$).
- `EA2`: 원본 효과가 발생하거나, 언젠가 허가가 도착함.
- `EA3`: 허가 도착 이후에도 원본 효과가 발생하지 않음(펜싱, $t > k$).
- `EA4`: 원본 효과가 없었고 재시도를 발행하면 재시도가 언젠가 효과를 냄.

1. **$2^4 = 16$ 부분집합 완전 분류 (`NLC.realizable_iff`, `executable_iff`)**: 16개 부분집합 중 **네 가정 모두(`EA1..EA4`)가 있을 때만** 안전성+효과 진행성이 실현 가능하며, 어느 하나라도 빠지면 임의의 이력 의존 정책에 대한 반례가 존재한다(`test1_impossible`, `test3_impossible`, `needs_fence`, `no_delivery`).
2. **효과 진행성 vs 호출자 보고 진행성 (`weaker_witness`)**: 호출자 보고 진행성(`U4`) 없이 효과 발생 자체만 요구하면, 제어기는 **양성 실행 영수증(`ackExec`)을 아예 관측하지 않고도**(허가가 올 때만 1회 재시도하고 아니면 영구 대기) `C ≤ 1 ∧ Live`를 만족할 수 있다. 반대로 동반 Paper 2(`nlc-v02/ReportLiveness.lean`)는 `U4`를 추가하는 순간 `EA6`(양성 영수증)가 수학적으로 필수가 됨을 증명한다.
3. **원자적 중복 제거(`EA5`, `NLCAtomic`)**: 서버 측 원자 중복 제거는 안전성($C \le 1$)을 즉시 주지만, 영구 패킷 유실을 막지 못해 단독으로는 진행성이 불가능하다(`atomic_alone_impossible`). 실현 가능성은 결국 수락 공정성(`Fair` vs `TailFair`, `fair_separation`)을 요구한다(`shared_live_iff`).

---

## 8. 0공리 검증 아키텍처, 추적표 및 범위 경계

| 구성 요소 | 스위트 | 정리 수 | 핵심 인증 결과 및 거부 변이 |
| :--- | :--- | :---: | :--- |
| Core & `HistoryCompression` | `RollingMemory_v2` | 179 | 비추이 호환성 실현(`compatible_iff`); 2비트 Moore/Mealy 기초 |
| Track 1 (타이밍 & 확률) | `RollingMemory_v2` | 74 | Mealy 1비트 `(1,1)`; 일직선 $P_1,P_2,P_3$; $S_4$ 바닥 $7/3$; $(3,5)$ 우위; `T1-memory`, `T1-mean` |
| Track 2 (비공유성) | `RollingMemory_v2` | 25 | `2/3` vs `3/2` 서로소; 정확 공유 코드 `=3`; 4축 최소성; `T2-update` |
| Track 3 ($H_0$/$H_1$, W–P) | `RollingMemory_v2` | 15 | 필수 비트 분리; 대수적 $I=H$; $\Ppres+\Pwrite \le 3/2$; `retain_blocks_write`; `T3-hits` |
| Track 4 (`T4.certify`) | `RollingMemory_v2` | 13 | $O(s^2 e+l+p)$ 안전/평균/최악/$1/(Qr)$; 4비트 32상태 필터; `T4-bias`, `T4-cycle`, `T4-act` |
| `NL2Contract v0.1` | `RollingMemory_v2` | 80 | `EA1..EA4` 16부분집합 완전 분류; `ackExec` 생략; `EA5` + `Fair`/`TailFair`; `NLC-halt` |
| **`T4v3Cert` + `QuotaPlant`** | **`nlc-v03`** | **10+6** | $\epsilon$-slack 짧은 분모; 커널 내 $\alpha$-BWC 지배; 전역 `dual_lower_bound`; 1비트 `-28.0%` |

- **3부작 스위트 회계**: `RollingMemory_v2`는 독립적으로 **386개 0공리 정리 + 8/8 변이 거부**를 제공하며, 공유 `nlc-v03/verify.sh`(80개 정리 · 15개 변이)는 Paper 1(44정리 · M9–M11, M13–M15)과 Paper 2(36정리 · M1–M8, M12)로 나뉜다(이 중 `T4v3Cert` 10정리 + `QuotaCooldownPlant` 6정리가 본 논문 Track 4의 직계 확장).
- **명시적 범위 경계**:
  1. `RandomMoore.optimal_bill`은 스텝별 독립 유한 지지 분포 클래스에 대한 정리다(무제한 외부 난수를 쓰는 비정상 적응 확률 전략은 범위 밖).
  2. `dual_lower_bound`는 임의 메모리 $M$의 모든 도달-합법 **결정론적** 피드백 정책에 대한 전칭 하한이다(유한 상태 MDP에서는 정상 결정론 정책이 확률 정책 포함 최적 평균 비용을 달성하므로 이론적으로 동일한 하한).
  3. `NL2Contract v0.1`은 추상 스트림 의미론이며, 실제 macOS/APFS/SQLite/XNU 물리 경계와 `U4` 보고 진행성은 동반 Paper 2에서 다룬다.
