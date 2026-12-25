# 1비트 전이 후 출력(Post-Transition) Moore 제어기의 정확 무리수 전역 하한($2\sqrt{3}-1$), 자원 분리, 그리고 완전 비용 상전이 지도

> **Lean 4 공리 0 형식 증명 기반 이론 논문 (Korean Edition)**
>
> - **영문 LaTeX 원고**: [`exact-moore-lower-bound.tex`](exact-moore-lower-bound.tex) · [`references.bib`](references.bib)
> - **형식 검증 코드**: [`../nlc-v03/`](../nlc-v03/) (Lean 4.16.0 & 4.33.1 양 버전 · 경고 0 · 공리 0 · 의미론적 오류 주입 15/15 거부)
> - **작성일**: 2026-12-26

---

## 초록 (Abstract)

본 논문은 하드웨어 분기·프리페치 예측기, 펌웨어 상태 기계, 경량 라우팅 제어기 등의 최소 구성 단위로 나타나는 **1비트(2상태) 전이 후 출력(post-transition) Moore 제어기**의 완전한 수학적 이론을 확립한다. 이 제어기는 매 스텝 새 입력 $x_t \in \{0,1\}$을 받아 1비트 래치 $q_t = u(q_{t-1}, x_t)$를 갱신한 뒤, **오직 갱신된 상태 $q_t$만 보고** 두 개의 전용 경로(적중 비용 $a$, 오답 비용 $b > a$)와 하나의 범용 안전 폴백 경로(비용 $u \in (a, b)$) 중 하나를 선택해 **직전 입력 $x_{t-1}$**을 맞혀야 한다. 표준 전이 전(pre-transition) Moore 기계나 Mealy 기계에서는 2상태만으로 1스텝 지연 추적이 오차 0으로 자명하게 풀리지만, 단일 1비트 래치 $q_t$가 **현재 출력($x_{t-1}$ 보존)**과 **차기 기억($x_t$ 쓰기)**을 동시에 겸하는 전이 후 출력 제약은 근본적인 쓰기–보존 병목과 비볼록 불완전 기억(imperfect recall) 미니맥스 기하학을 만든다.

본 논문은 아래 4대 정리군을 증명하며, **모든 정리는 Lean 4 커널에서 공리 의존성 0**(`propext`·`Classical.choice`·`Quot.sound`·`native_decide`·`Mathlib` 실수체 전부 미사용)으로 Lean 4.16.0과 Lean 4.33.1 양 버전에서 기계적으로 검증되었다:

1. **닫힌 루프 쓰기–보존 삼분법 (`Track3ClosedLoop`)**: 모든 16개 결정론적 1비트 갱신 규칙의 무한 지평 닫힌 루프에서 1스텝 정적 착시(`keep` = $5/6$)가 $1/2$로 붕괴하며, 정확히 4개 교대 리셋(패리티) 계열 규칙만이 유일한 보존 상한 $(P_{\mathrm{preserve}}, P_{\mathrm{write}}) = (2/3, 5/6)$을 달성하고, 2개 덮어쓰기 규칙이 $(1/2, 1)$, 나머지 10개 규칙은 $(1/2, 1/2)$로 붕괴한다.
2. **확률화 자원 분리 정리 ($W = 3$ 경계, `Track1RandomPareto`)**: 대칭 비용 $(1,3,5)$에서 갱신과 출력을 독립 추첨하는 **2층 제어기**는 순수 자연수 반대부호 항등식 $q_1 + u_{00}d_1 = q_0 + u_{01}d_0$에 의해 3주기 $\{0^*, 1^*, (01)^*\}$만으로 $W_{\mathrm{obliv}} \ge 3$ (및 $W_{\mathrm{obliv}} \le 3 \Rightarrow E \ge 3$) 벽에 갇힌다. 반면 같은 스텝에서 `(갱신표, 출력표)` 쌍을 결합 추첨하는 **3층 제어기**(여전히 순수 Moore)는 6면 주사위 4표($D=6$)만으로 $E \le 67/27 \approx 2.4815$와 **적응적 최악** $W_{\mathrm{adapt}} \le 59/21 \approx 2.8095 < 3$을 달성하고, 5표 등화기($D=30$)는 $E \le 1477/600 \approx 2.4617$과 모든 비적응적 입력열에 대한 $W_{\mathrm{obliv}} \le 557/225 \approx 2.4756 \ll 3$을 달성한다.
3. **일반 비용표 $(a, u, b)$의 완전 $\gamma$-상전이 지도 (`Track1GammaPhase`)**: 무차원 본전 비율 $\gamma = \frac{u-a}{b-a} \in (0,1)$에 대해, 결정론 144개 표 전체는 $\gamma \le 1/4$에서 순수 범용 $u$를 못 이기고(정확한 $75\%$ 조건부 적중 상한), $1/4 < \gamma < 3/8$에서 하이브리드(1전용+1범용) 패리티가 순수 범용과 64개 순수 2전용을 동시 지배하며, $\gamma > 3/8$에서 순수 2전용이 평시 우위를 잡는다. 반면 확률 3층 2표 혼합(`mixCtrl`)은 **모든 $\gamma > 0$에서 결정론 $1/4$ 벽을 돌파**하며, $\gamma \ge 1/2$에서는 `elimUniv`가 모든 입력열에서 비용 증가 없이 범용 경로를 완전 퇴출시키고, $0 < \gamma < 1/2$에서는 3경로+1비트 기억이 모두 본질적으로 활약한다.
4. **63-심플렉스 $\Delta^{63}$ 전체의 정확 무리수 전역 하한 $W_{\mathrm{obliv}}^* \ge 2\sqrt{3}-1$ (`Track1ExactLowerBound` · `Track1ExactCert`)**: 모든 유효 3층 제어기 $d \in \Delta^{63}$는 비-Sturmian 주기 `0011`을 포함한 6개 정본 주기열 $\Sigma_6 = \{0^*, 1^*, (01)^*, (001)^*, (011)^*, (0011)^*\}$ 중 최소 하나에서 정확히 $2\sqrt{3}-1 \approx 2.4641016\ldots$ 이상의 정상상태 비용을 치른다. 순수 자연수 부등식 $12\cdot\mathrm{den}^2 \le (\mathrm{cost} + \mathrm{den})^2$로 표현된 이 정리는 1차 아핀 산술의 곡률 벽을 돌파하기 위해 **국소 $\mathbb{Z}[\sqrt{3}]$ 정확 대수($B_{\mathrm{loc}}(1/128)$, 9개 `rfl` 다항식 증명서)**와 **외부 2차 Taylor Model (`Tm2`, 4×4 헤시안 + 대각 2차 완성 `loSep`, 1,603 외부 리프 · 326 청크)**을 결합한 2단 하이브리드 반사 검증기로 공리 0 완전 증명되었다.

---

## 1. 서론: 왜 1비트 래치 하나에서 $2\sqrt{3}-1$이 튀어나오는가?

하드웨어 예측기, 펌웨어 제어기, 경량 작업 라우터 등 많은 시스템은 다음과 같은 최소 의사결정 컴포넌트를 공유한다:
- **2개의 전용 고속 경로** ($\mathsf{zero}, \mathsf{one}$): 직전 레짐 $x_{t-1} \in \{0,1\}$을 맞히면 낮은 비용 $a$, 틀리면 높은 패널티 비용 $b > a$.
- **1개의 범용 안전 폴백 경로** ($\mathsf{univ}$): 입력과 무관하게 항상 중간 비용 $u \in (a, b)$.
- **1비트의 가변 기억** ($|Q| = 2$): 이전 상태 $q_{t-1}$과 현재 입력 $x_t$로부터 새 상태 $q_t = u(q_{t-1}, x_t)$를 계산.

만약 출력을 전이 전에 내거나($r(q_{t-1})$) 현재 입력을 직접 참조하는 Mealy형($r(q_{t-1}, x_t)$)이라면, 단순히 $q_t = x_t$를 저장해 두는 것만으로 1스텝 지연 비트 $x_{t-1}$을 오차 0(매 스텝 비용 $a$)으로 맞힐 수 있다.

그러나 **전이 후 출력(post-transition Moore)** 규율에서는 출력을 오직 갱신 직후의 단일 래치 $q_t$에서만 읽어야 한다($r(q_t)$). 그러면 $q_t$ 1비트에 두 가지 상충하는 의무가 동시에 걸린다:
- **보존(Preserve)**: 지금 당장 $x_{t-1}$을 맞히려면 $q_t$가 $x_{t-1}$ 정보를 담고 있어야 한다.
- **쓰기(Write)**: 다음 스텝에서 $x_t$를 맞히려면 $q_t$가 $x_t$ 정보를 기록해야 한다.

이 1비트 충돌 때문에 2상태 기계 하나 안에서 서로 다른 네 분야의 핵심 수학 구조가 한꺼번에 나타난다:
1. 불완전 기억(imperfect recall) 행동전략에서의 **Kuhn 정리 붕괴와 `0.024` 비볼록 쌍대 갭**;
2. 음의 기울기 아핀 신념 사상에서의 **비-Sturmian 주기열 `0011` 활성화**;
3. 명목 기대 비용($E$)과 적대적 최악 비용($W$)의 **Beyond Worst-Case(BWC) 파레토 경계**;
4. 1차 아핀 산술의 곡률 벽을 돌파하는 **국소 $\mathbb{Z}[\sqrt{3}]$ 대수 + 외부 2차 Taylor Model 하이브리드 형식 증명**.

### 논문 정리 ↔ Lean 4 0공리 정본 대조표

| 논문 정리 | Lean 4 모듈 | 공개 정리 식별자 (공리 0 · 4.16.0 & 4.33.1) |
| :--- | :--- | :--- |
| 정리 3.1 (닫힌 루프 삼분법) | [`Track3ClosedLoop.lean`](../nlc-v03/Track3ClosedLoop.lean) | `closed_loop_preserve_ceiling`, `closed_loop_non_parity_preserve_half`, `closed_loop_sum_ceiling`, `closed_loop_trivial_collapse`, `closed_loop_pareto_attained` |
| 정리 4.1–4.2 (2층 $W=3$ 벽) | [`Track1RandomPareto.lean`](../nlc-v03/Track1RandomPareto.lean) | `tier2_cannot_beat_w3`, `tier2_w_le_3_has_cost3_invariant`, `tier2_w_le_3_forces_nominal_ge_3` |
| 정리 4.3 (3층 $W<3$ 돌파) | [`Track1RandomPareto.lean`](../nlc-v03/Track1RandomPareto.lean) | `tier3_die6_nominal_and_adaptive_break_3`, `tier3_near_sqrt3_nominal_bound`, `tier3_near_sqrt3_oblivious_w_breaks_3` |
| 정리 5.1 (결정론 $\gamma$ 상전이) | [`Track1GammaPhase.lean`](../nlc-v03/Track1GammaPhase.lean) | `det_gamma_le_quarter_univ_optimal`, `det_hybrid_beats_universal_and_pure_spec` |
| 정리 5.2 (확률 $\gamma$ 상전이) | [`Track1GammaPhase.lean`](../nlc-v03/Track1GammaPhase.lean) | `rand_shatters_det_quarter_wall`, `rand_gamma_ge_half_univ_eliminated`, `rand_gamma_lt_half_all_three_routes_active` |
| 기준선 1차 AA 하한 ($12/5$) | [`Track1RandomLowerBound.lean`](../nlc-v03/Track1RandomLowerBound.lean) · [`Track1LowerBoundCert.lean`](../nlc-v03/Track1LowerBoundCert.lean) | `verifyTree_global_sound`, `tier3_obliv_lower_bound`, `tier3_pareto_sandwich` |
| 정리 6.1 (국소 $\mathbb{Z}[\sqrt{3}]$ 마감) | [`Track1ExactLowerBound.lean`](../nlc-v03/Track1ExactLowerBound.lean) | `polyPosOnBox_sound`, `local_box_exact_sound` |
| 정리 6.2 (2차 Taylor Model 검증기) | [`Track1ExactLowerBound.lean`](../nlc-v03/Track1ExactLowerBound.lean) | `verifyLeafTm2_sound`, `verifyExactTree_sound`, `verifyExactTree_global_sound` |
| **정리 6.3 (정확 $2\sqrt{3}-1$ 전역 하한)** | [`Track1ExactCert.lean`](../nlc-v03/Track1ExactCert.lean) (+ `1..5`) | **`tier3_exact_2sqrt3_minus_1_lower_bound`**, **`tier3_exact_pareto_sandwich`** |

---

## 2. 형식 모델과 순수 자연수 무리수 인코딩

### 2.1 비용 사양과 3계층 제어기 공간
- **비용 사양 (`CostSpec`)**: 정수 $a < u < b$, 본전 비율 $\gamma \coloneqq \frac{u - a}{b - a} \in (0, 1)$. 조건부 적중률이 $h$일 때 전용 경로가 범용 경로를 이길 필요충분조건은 $h a + (1-h) b < u \iff h > 1 - \gamma$이다. 대칭 표준 벤치마크는 $(1, 3, 5)$ ($\gamma = 1/2$, $u = (a+b)/2$)이다.
- **결정론 2상태 Moore 표**: 4비트 전이표 $(u_{00}, u_{01}, u_{10}, u_{11})$와 2상태 출력 $(r_0, r_1) \in \{\mathsf{zero}, \mathsf{one}, \mathsf{univ}\}^2$의 쌍으로 총 $16 \times 9 = 144$개(`DetMooreTable`), 범용을 뺀 순수 2전용 표는 $16 \times 4 = 64$개(`PureMooreTable`).
- **2층 제어기 (`Tier2Ctrl`, 독립 확률화)**: 매 스텝 전이 확률 $u_{q,x}/D$와 출력 확률 $z_{q'}/D$를 서로 **독립인 동전**으로 추첨. 대칭 비용 $(1,3,5)$ ($\gamma = 1/2$)에서는 $\mathsf{univ}$의 기대 비용($3$)이 $50{:}50$ 전용 추첨과 정확히 동일하므로 2층 정의에서 $\mathsf{univ}$를 빼도 일반성을 잃지 않는다.
- **3층 제어기 (`JointDist` / `GenJointDist`, 결합 표 확률화)**: 심플렉스 $\Delta^{63}$(또는 $\Delta^{143}$) 위의 유리수 가중 분포 $d = \{(w_i, \tau_i)\}$ ($\sum w_i = D > 0$)에서 **매 스텝 표 $\tau \sim d$ 하나를 독립 추첨**해 $q_t = u_\tau(q_{t-1}, x_t)$와 $r_\tau(q_t)$를 함께 실행한다(시간 시작 시 1회 추첨하는 사전 혼합전략이 아니라 매 스텝 추첨하는 **행동전략**).

### 2.2 아핀 신념 갱신과 세 가지 성능 지표
비적응적(oblivious) 입력열 $\mathbf{x} = (x_1, \dots, x_n)$에서 상태 신념 $y_t = \Pr[q_t = 1]$은 구간 $[0, 1]$ 위의 두 아핀 사상으로 진화한다:
$$f_x(y) = p_x + s_x y, \qquad s_0 = p_2 - p_0 \in [-1, 1], \quad s_1 = p_3 - p_1 \in [-1, 1].$$
임의의 주기열 $\sigma = (x_1, \dots, x_L)$의 합성 사상 $f_\sigma(y) = a_\sigma y + b_\sigma$는 $a_\sigma < 1$일 때 유일한 불변 신념 $y_\sigma^* = b_\sigma / (1 - a_\sigma)$과 정확한 정상상태 스텝당 비용 $C_\sigma(d)$를 갖는다. 퇴화 경우 $a_\sigma = 1$ ($b_\sigma = 0$, 예: `keep`)에서는 모든 $y \in [0,1]$이 불변이며, `IsInvCycle` / `lf01`은 양 끝점 $y=0, 1$을 모두 인증(`cycleCostGe_of_endpoints`)해 선형성으로 모든 불변 신념에 대한 하한을 확보한다.
- **명목 평균 비용 $E(d)$**: i.i.d. 균일 비트 $x_t \sim \mathrm{Bernoulli}(1/2)$ 하의 장기 평균 비용.
- **비적응적 최악 비용 $W_{\mathrm{obliv}}(d)$**: 임의 결정론적 입력열 $\mathbf{x} \in \{0,1\}^\omega$와 초기 신념 $y_0 \in [0,1]$에 대한 장기 평균 상한 ($\ge \sup_{\sigma} C_\sigma(d)$). $|a_\sigma| < 1$인 수축 주기열은 임의 초기 신념에서 $y_\sigma^*$로 기하 수렴하고, $|a_\sigma| = 1$이면 인증된 불변 신념 출발로 $C_\sigma(d)$를 직접 달성한다.
- **적응적 최악 비용 $W_{\mathrm{adapt}}(d)$**: 제어기의 내부 상태 $q_{t-1}$을 훔쳐보고 다음 $x_t$를 고르는 적대자 상대로의 최악 평균 비용.

### 2.3 `Real`·`Mathlib` 없는 순수 자연수 무리수 진술
주기열 $\sigma$의 정확한 불변 신념 $y_\sigma^* = \mathrm{num}/(\mathrm{num}+\mathrm{bar})$에서 스케일된 정수 비용 $\mathrm{cost} \in \mathbb{N}$과 분모 $\mathrm{den} = |\sigma|(\mathrm{num}+\mathrm{bar}) D^{|\sigma|} > 0$에 대해, $\mathrm{cost}/\mathrm{den} \ge 2\sqrt{3} - 1$은 양변이 음이 아니므로 다음 **순수 $\mathbb{N}$ 부등식**과 정확히 동치다:
$$12 \cdot \mathrm{den}^2 \;\le\; (\mathrm{cost} + \mathrm{den})^2 \qquad (\text{\texttt{CycleCostGe2Sqrt3Sub1}}).$$

---

## 3. 닫힌 루프 쓰기–보존 삼분법 (모든 16개 결정론적 1비트 규칙)

1스텝 정적 비교에서는 직전 입력에 대한 인공적 사전분포 때문에 상태 유지 규칙 $\mathsf{keep}(q,x) = q$가 $(P_{\mathrm{preserve}}, P_{\mathrm{write}}) = (5/6, 1/2)$를 달성하는 것처럼 보인다. 그러나 무한 지평 닫힌 루프로 돌리면 이 착시는 완전히 무너진다.

**정리 3.1 (`Track3ClosedLoop.lean`, 5개 정리 · 공리 0 · M9 거부).**
모든 16개 결정론적 1비트 갱신 규칙 $r$, 모든 읽기 쌍 $(d, e)$, 모든 초기 상태 $(q_0, x_0)$, 모든 지평 $n$에 대해:
1. $P_{\mathrm{preserve}} \le 2/3$ ($8/12$)이며 $P_{\mathrm{preserve}} + P_{\mathrm{write}} \le 3/2$ ($18/12$)이다.
2. 전체 16개 규칙은 정확히 3개 동치류로 분할된다:
   - **교대 리셋(패리티) 계열 4종** ($x \land \neg q$, $\neg x \land \neg q$, $\neg q \lor x$, $\neg q \lor \neg x$ — 한 상태에서는 $x$를 기록하고 다른 상태에서는 리셋하며, 불 대수의 `XOR`/`XNOR`와는 별개; Lean 식별자 `.parity`): 유일하게 닫힌 루프 보존 상한 **$(2/3, 5/6)$** (합 $3/2$) 달성.
   - **덮어쓰기 2종** ($x$, $\neg x$): **$(1/2, 1)$** (합 $3/2$).
   - **나머지 10종** (상수, `keep`/`flip`, `XOR`/`XNOR`, 흡수 `AND`/`OR`): 모두 **$(1/2, 1/2)$** (합 $\le 1$)로 붕괴 — 특히 `keep`은 정적 $5/6$에서 닫힌 루프 $1/2$로 급락한다.

---

## 4. 날카로운 확률화 자원 분리: 2층(독립) vs 3층(결합)

대칭 비용 $(1,3,5)$에서 결정론 제어기의 $(E, W)$ 파레토 경계는 $(7/3, 5)$, $(8/3, 4)$, $(3, 3)$으로, $W \le 3$을 만족하려면 반드시 $E \ge 3$이어야 한다. 확률화가 이 $W = 3$ 벽을 깰 수 있는지는 **전이 난수와 출력 난수를 결합하는가 여부**에 따라 정반대로 갈린다.

### 4.1 2층(독립 추첨)의 불가능성
**정리 4.1–4.2 (`Track1RandomPareto.lean`, `tier2_cannot_beat_w3`, `tier2_w_le_3_forces_nominal_ge_3`).**
임의의 유효 유리수 2층 제어기 $c$에 대해 1주기 분모 $d_0 = (D - u_{10}) + u_{00}$, $d_1 = (D - u_{11}) + u_{01}$과 2주기 신념 분자
$$q_0 \coloneqq u_{00}(D - u_{01}) + u_{10} u_{01}, \qquad q_1 \coloneqq u_{01}(D - u_{00}) + u_{11} u_{00}$$
은 순수 자연수 항등식
$$q_1 + u_{00} d_1 \;=\; u_{00} D + u_{01} D \;=\; q_0 + u_{01} d_0$$
을 만족한다. 따라서 $(y_{1^*} - y_{0^*})$와 $(y_{(01)^*,1} - y_{(01)^*,0})$는 항상 **같은 부호**를 가지며, $(01)^*$에서는 현재 입력과 직전 입력이 반대($x_{t-1} = 1 - x_t$)이므로 정답 기준 신념 차이 $(y_{1^*} - y_{0^*})$ ($x_{t-1} = x_t$)와 $(y_{(01)^*,0} - y_{(01)^*,1})$ ($x_{t-1} = 1 - x_t$)이 읽기 기울기 $(z_1 - z_0)$에 대해 항상 **반대 부호**를 띤다. 이로 인해 3개 주기열 $\{0^*, 1^*, (01)^*\}$에서 항상:
1. $W_{\mathrm{obliv}}(c) \ge 3$ (세 주기 모두 $< 3$인 것은 불가능).
2. 세 주기 모두 $\le 3$이면 양 입력 $(0, 1)$ 모두에 불변인 0-편향 신념 $p^*$가 존재해, 임의 지평 $n$에서 $E(c) \ge 3$이 강제된다.

### 4.2 3층(결합 추첨)의 $W = 3$ 벽 돌파
5개의 순수 Moore 표 $\tau_1 = (1000; 0,1)$, $\tau_2 = (0011; 1,0)$, $\tau_3 = (1011; 1,0)$, $\tau_4 = (0010; 1,0)$, $\tau_5 = (1010; 1,1)$을 매 스텝 하나의 난수로 결합 추첨하면 $W = 3$ 벽이 완전히 무너진다.

**정리 4.3 (`Track1RandomPareto.lean`, `tier3_die6_nominal_and_adaptive_break_3`, `tier3_near_sqrt3_oblivious_w_breaks_3`, M10 거부).**
1. **6면 주사위 4표 (`die6Dist`, $D=6$, 가중치 $2, 2, 1, 1$)**: 명목 비용 $E \le 67/27 \approx 2.4815$이면서, 내부 상태 $q_{t-1}$을 읽는 **적응적 적대자 상대로도** $W_{\mathrm{adapt}} \le 59/21 \approx 2.8095 < 3$을 달성한다.
2. **5표 등화기 (`nearSqrt3Dist`, $D=30$, 가중치 $11, 7, 5, 4, 3$)**: 명목 비용 $E \le 1477/600 \approx 2.4617$이며, 2조각 볼록 선형 신념 잠재함수를 통해 **모든 길이의 임의 비적응적 입력열 $\mathbf{x}$에 대해** $W_{\mathrm{obliv}} \le 557/225 \approx 2.4756 \ll 3$을 달성한다.

---

## 5. 일반 비용표 $(a, u, b)$의 완전 $\gamma$-상전이 지도

무차원 본전 비율 $\gamma = \frac{u - a}{b - a} \in (0, 1)$에 따른 결정론(144개 표 전체) 대 확률 3층($\Delta^{143}$)의 완전한 상전이 구조는 다음과 같다:

| $\gamma = \frac{u-a}{b-a}$ 구간 | 결정론 2상태 Moore (전체 144표) | 확률 3층 결합 추첨 (`GenJointDist`, $\Delta^{143}$) |
| :--- | :--- | :--- |
| **$0 < \gamma \le 1/4$** | **순수 범용 $u$ 절대 최적** (`75%` 조건부 적중 상한으로 144표 전부 $E \ge u$) | **`mixCtrl`이 결정론 $1/4$ 벽 돌파** ($E < u$ 및 $W_{\mathrm{adapt}} < \frac{a+b}{2}$, 3경로+1비트 활성) |
| **$1/4 < \gamma < 3/8$** | **하이브리드 패리티(`tblHybridParity`) 단독 우위** ($\frac{8u+3a+b}{12} < \min(u, \frac{2a+b}{3})$) | **3경로+1비트 모두 활성** ($E < u$ 및 $W_{\mathrm{adapt}} < \frac{a+b}{2}$) |
| **$3/8 \le \gamma < 1/2$** | **순수 2전용 패리티 평시 우위** ($\frac{2a+b}{3} \le \frac{8u+3a+b}{12}$) | **3경로+1비트 모두 활성** ($E < u$ 및 $W_{\mathrm{adapt}} < \frac{a+b}{2}$) |
| **$\gamma \ge 1/2$** | 순수 2전용 평시 우위 (단, 최악 방어용으로 범용 잔존) | **범용 경로 완전 퇴출 (`elimUniv`)** — 모든 입력열에서 비용 증가 없이 `.univ` 제거 가능 |

**정리 5.1–5.2 (`Track1GammaPhase.lean`, 5개 정리 · 공리 0 · M13 거부).**
- **결정론 $1/4$ 벽**: 순수 2전용의 평균 적중률 한계($2/3 \Rightarrow \gamma = 1/3$)와 달리, 불확실한 상태($q=0$)에서는 범용 경로를 쓰고 확실한 상태($q=1$)에서만 전용 경로를 쓰면 조건부 적중률이 정확히 **$3/4 = 75\%$**까지 올라가 결정론 임계치가 $1/3$이 아닌 정확히 **$1/4$**이 된다. 24-배율 정수 Bellman 잠재함수로 전체 144개 표가 $4\cdot\mathrm{hit} \le 3\cdot\mathrm{used}$를 넘지 못함을 증명했다.
- **확률화의 $1/4$ 벽 돌파**: 2표 혼합 `mixCtrl` ($D = 2(b-a)$, `OverwriteUniv`에 $D-1$, `KeepSpec`에 $1$)은 평소 $1-\varepsilon$ 확률로 $x_t$를 정직하게 기록해 래치를 거의 $100\%$ 정확하게 유지하고, 드물게 $\varepsilon$ 확률로 `KeepSpec`을 뽑아 거의 $100\%$ 적중률로 수확함으로써 **모든 정수 비용 $a < u < b$ ($u - a \ge 1$)에서** $E = u - \frac{4(u-a)-1}{8(b-a)} < u$를 달성한다. 또한 $0 < \gamma < 1/2$에서는 무기억 50:50 전용 기준선 $(a+b)/2$도 깨는 $W_{\mathrm{adapt}} < (a+b)/2$를 동시에 만족한다(순수 $\mathsf{univ}$의 $E = W_{\mathrm{adapt}} = u$와 대비).
- **$\gamma \ge 1/2$ 범용 퇴출**: $\gamma \ge 1/2$이면 범용 비용 $u$가 50:50 무작위 전용 평균 $(a+b)/2$ 이상이므로, `elimUniv`가 모든 `.univ`를 50:50 전용으로 치환해도 전이 동역학은 불변이고 모든 입력열에서 기대 비용이 늘어나지 않는다. (단, 단일 요청 분산 0인 하드 데드라인 제약이 있을 때는 예외다.)

---

## 6. $\Delta^{63}$ 전체의 정확 무리수 전역 하한 $W_{\mathrm{obliv}}^* \ge 2\sqrt{3}-1$

### 6.1 비볼록 미니맥스, 비-Sturmian `0011`, 그리고 1차 AA의 곡률 벽
3층 분포 $d \in \Delta^{63}$의 주기 비용은 4차원 전이 확률 $p = (p_0, p_1, p_2, p_3) \in [0,1]^4$과 Fréchet–Hoeffding 결합 경계 $|\Delta z_0| \le \min(p_0+p_2, 2-p_0-p_2)$, $|\Delta z_1| \le \min(p_1+p_3, 2-p_1-p_3)$를 만족하는 상관 계수 $(\Delta z_0, \Delta z_1)$로 완전히 결정된다. 상태/입력 반전 대칭($\mathbb{Z}_2 \times \mathbb{Z}_2$)으로 탐색 영역은 기본 영역 $\mathcal{F} = \{p \in [0,1]^4 \mid p_0+p_2 \le p_1+p_3,\; \sum p_i \le 2\}$로 $1/4$ 축소된다.

기본 영역 내 유일한 전역 극소점 $p^*$ 자체는 $s_0^* = 1 - 1/\sqrt{3} \approx +0.42265 > 0$, $s_1^* = 0$으로 음의 기울기가 아니지만, $\mathcal{F}$ 내부에서 방향 반전 기울기($s_0 < 0$ 또는 $s_1 < 0$, $p^*$를 통과하는 $s_1 = 0$ 경계 직후 포함)를 가진 제어기들은 5개 Sturmian 주기열만으로 차단되지 않는다. 따라서 최단 비-Sturmian 주기열 **`0011`**을 추가한 6주기 차단 집합 $\Sigma_6 = \{0^*, 1^*, (01)^*, (001)^*, (011)^*, (0011)^*\}$이 외부 음의 기울기 영역과 $p^*$ 국소 $(w_1 \le 0, w_2 \ge 0)$ 사분면 모두를 닫는 데 필수적이다. 여기서 0-편향 조합 4종 $F_A, F_B, F_C, F_D$가 도출된다:
$$F_A = \tfrac{1}{4}C_0 + \tfrac{1}{4}C_1 + \tfrac{1}{2}C_{01},\quad F_B = \tfrac{1}{4}C_1 + \tfrac{3}{4}C_{001},\quad F_C = \tfrac{1}{4}C_0 + \tfrac{3}{4}C_{011},\quad F_D = C_{0011}.$$

기본 영역 내 유일한 전역 극소점은
$$p^* \;=\; \left(0,\; \frac{3-\sqrt{3}}{2},\; 1 - \frac{1}{\sqrt{3}},\; \frac{3-\sqrt{3}}{2}\right) \;\approx\; (0,\; 0.633975,\; 0.422650,\; 0.633975)$$
이며, 이 점에서 **4개 조합이 동시에 $F_A(p^*) = F_B(p^*) = F_C(p^*) = F_D(p^*) = 2\sqrt{3}-1$로 등화**된다. $p^*$ 주변 $(w_1, w_2)$의 4개 부호 사분면은 각각 $(+,-) \mapsto F_A$, $(+,+) \mapsto F_B$, $(-,-) \mapsto F_C$, $(-,+) \mapsto F_D = C_{0011}$로 1:1 인증되며(`local_quadA..D_exact`), $w_0 = w_1 = w_2 = 0$에서 $w_t = s_1$을 변화시키는 접선 방향은 4개 조합 모두 1차 미분이 0이어서 얕은 2차 곡률($\Delta V \approx 2.5 r^2$)만 남는다. 이것이 1차 아핀 산술(`SAa`, 래핑 오차 $\approx 15 r^2$)이 $12/5 = 2.40$(1,277리프) 기준선은 가볍게 닫지만 정확한 무리수 극값 $2\sqrt{3}-1$에서는 곡률 벽에 막히는 정확한 기하학적 이유다.

### 6.2 2단 하이브리드 검증 아키텍처 (국소 $\mathbb{Z}[\sqrt{3}]$ + 외부 2차 Taylor Model)

```mermaid
flowchart TD
    R["기본 영역 F ⊂ [0,1]^4 (ℤ₂ × ℤ₂ 대칭 축소)"] --> S1{"영역 분할"}
    S1 -->|"B_loc(1/128) ∋ p*"| L["1단 · 국소 ℤ[√3] 정확 대수\n평행이동 좌표 (w0, w1, w2, wt)\n9개 커널 rfl 다항식 양수성 증명서\n(local_box_exact_sound · 3리프)"]
    S1 -->|"외부 F \ B_loc(1/128)"| E["2단 · 외부 하이브리드 B&B\n목표 유리수 3027889 / 1228800 > 2√3 - 1\n1차 AA (702) + Lf01 (1) + 2차 Tm2 (900, 972 스테이지)\n4×4 헤시안 + 3차 잔차 invPos + 대각 2차 완성 loSep"]
    S1 -->|"대칭 영역 밖"| P["대칭 가지치기 (333리프)"]
    L --> C["tier3_exact_2sqrt3_minus_1_lower_bound\n∀ d ∈ Δ⁶³, W_obliv(d) ≥ 2√3 - 1 (공리 0)"]
    E --> C
    P --> C
```

1. **1단 — 국소 $\mathbb{Z}[\sqrt{3}]$ 정확 대수 (`local_box_exact_sound`, [Track1ExactLowerBound.lean](../nlc-v03/Track1ExactLowerBound.lean))**:
   $B_{\mathrm{loc}} = [0, \frac{1}{128}] \times [\frac{80}{128}, \frac{82}{128}] \times [\frac{53}{128}, \frac{55}{128}] \times [\frac{80}{128}, \frac{82}{128}]$ 위에서 순서환 `Z3`($\mathbb{Z}[\sqrt{3}]$)를 공리 0으로 직접 구현하고, $p^*$ 중심 평행이동 좌표 $(w_0, w_1, w_2, w_t)$로 변환한 뒤 9개 커널 `rfl` 다항식 양수성 증명서(`polyPosOnBox_sound`)로 국소 상자 전체에서 정확히 $\ge 2\sqrt{3}-1$임을 증명한다.
2. **2단 — 외부 2차 Taylor Model (`Tm2`) + 1차 AA 하이브리드 B&B (`verifyLeafTm2_sound`, `verifyExactTree_global_sound`)**:
   외부 $\mathcal{F} \setminus B_{\mathrm{loc}}$에서는 1 ULP 정밀도의 유리수 문턱 $T_{\mathrm{exact}} = \frac{3{,}027{,}889}{1{,}228{,}800} \approx 2.46410238 > 2\sqrt{3}-1$을 사용한다(`M14`: $3{,}027{,}888$로 1만 내려도 거부).
   4차원 2차 테일러 모델 `Tm2`($S_2 = 16 \cdot 1{,}228{,}800$, 상수 1 + 선형 4 + 대칭 $4\times 4$ 헤시안 10 + 오차 1 = 16정수)는 **3차 잔차 $O(r^3)$ 역수 (`Tm2.invPos`)**와 **대각 2차 완성 하한 (`loSep`)**으로 계곡 곡률을 온전히 보존해 외부 전체를 **1,603개 리프(AA 702 + Lf01 1 + 2차 TM2 900, 972 스테이지) + 국소 3리프 + 대칭 333리프**로 닫는다.

**정리 6.3 (`Track1ExactCert.lean`, 공리 0 · Lean 4.16.0 & 4.33.1).**
1. **`tier3_exact_2sqrt3_minus_1_lower_bound`**: 임의의 유효 3층 제어기 $d \in \Delta^{63}$에 대해 $\Sigma_6$ 중 최소 한 주기열의 정상상태 비용이 정확히 $2\sqrt{3}-1$ 이상이다($12\cdot\mathrm{den}^2 \le (\mathrm{cost}+\mathrm{den})^2$).
2. **`tier3_exact_pareto_sandwich`**: 정리 4.3(2)와 결합해 최종 전역 샌드위치
   $$2\sqrt{3} - 1 \;\approx\; 2.4641016 \;\le\; W_{\mathrm{obliv}}^* \;\le\; \frac{557}{225} \;\approx\; 2.4755556$$
   를 공리 0으로 봉인한다(하한 갭 `0.0000` 완전 해소).

---

## 7. 공리 0 형식 검증 엔지니어링 및 오류 주입 감사

1. **숨은 `propext` 원천 차단**: Lean 4 표준 라이브러리의 `simp only`, `Nat.pow_add`, `Nat.sub_sub`, 그리고 와일드카드 자연수 패턴 매칭(`_sparseCasesOn` → `Nat.hasNotBit`)이 몰래 `propext`를 끌어들이는 문제를 전부 `rw` 체인, 귀납 보조정리(`pow_add2`, `nat_sub_sub`), 명시적 `| 0 => | k + 1 =>` 매칭으로 대체해 모든 80개 공개 정리에서 공리 0을 달성했다.
2. **Lean 4.16.0 단일 파일 누적 커널 하트비트 돌파**: Lean 4.16.0은 단일 파일 내 최상위 선언들의 커널 하트비트가 누적되므로, 1·2단계 `Tm2` 가중치 우선화로 스테이지 수를 `1,363 → 972`로 줄이고 자동 중량 서브트리 분할로 인증서를 5개 독립 병렬 모듈(`Track1ExactCert1..5.lean`) + 메인(`Track1ExactCert.lean`)으로 나눠 파일당 최대 242 스테이지(< 26% 예산)로 안정화했다.
3. **의미론적 오류 주입 15/15 거부 (`nlc-v03/verify.sh`)**: 공용 `nlc-v03` 검증 스위트가 통합 관리하는 15건의 의미론적 변이 중 본 논문의 44개 정리에 대응하는 6건(`M9` Track 3 상한 $8 \to 7$, `M10` 상한 $557 \to 556$, `M11` 기준선 $2.40 \to 2.50$, `M13` 결정론 $75\%$ 상한 $72 \to 71$, `M14` 무리수 브리지 $3{,}027{,}889 \to 3{,}027{,}888$ — 1 ULP = $8.14 \times 10^{-7}$ 감소시켜 $2.4641015625$로 $2\sqrt{3}-1$보다 불과 $5.3 \times 10^{-8}$ 아래, `M15` TM2 부호 플래그 반전; 나머지 `M1–M8, M12` 9건은 동반 OS 검증 모듈 담당) 포함 15건 전원이 Lean 4.16.0과 4.33.1 양 버전에서 거부된다.

---

## 8. 선행 연구 대비 위치 및 남은 열린 문제

- **선행 연구 위치**:
  - 유한 메모리 확률 오토마타 및 개인 수열 예측(Hellman–Cover 1970/1971, Feder–Merhav–Gutman 1992): 전이 전/Mealy 출력이 아닌 **전이 후 1비트 Moore 병목**과 무리수 상수 $2\sqrt{3}-1$($\rho^* = 2-\sqrt{3}$)을 새롭게 규명.
  - 불완전 기억 게임 & BWC 합성(Piccione–Rubinstein 1997, Tewolde et al. IJCAI 2024, Bruyère et al. 2017): 1비트 행동전략에서의 Kuhn 정리 붕괴·`0.024` 쌍대 갭·2층/3층 자원 분리·일반 $\gamma$ 상전이를 공리 0으로 완전 닫음.
  - 에르고딕 최적화(Bousch 2000, Jenkinson 2006/2019): 방향 반전 아핀 사상에서 최단 비-Sturmian 주기열 `0011`의 필연성을 구체적으로 실증.
  - 정리증명기 내 검증된 테일러 모델 B&B(Stolfi–Figueiredo 1997, Makino–Berz 2003, Lean 4 반사 인증): 외부 오라클이나 `native_decide` 없이 순수 커널 `rfl`로 국소 $\mathbb{Z}[\sqrt{3}]$ + 외부 4D 2차 `Tm2`를 결합.
- **열린 문제 (투명하게 분리)**:
  1. $p^*$로 수렴하는 유리수 3층 등화기 열 $d_k$ ($W_{\mathrm{obliv}}(d_k) \to 2\sqrt{3}-1$)의 Lean 내부 상한 형식화 (현재 유한 분모 $D=30$ 상한은 $557/225 \approx 2.4756$, 갭 $0.01145$).
  2. 내부 상태 $q_{t-1}$을 관측하는 적응적 적대자 하한 $W_{\mathrm{adapt}}^*$의 정확한 전역 극값 규명 (현재 상한 $59/21 \approx 2.8095$).
  3. 일반 $b \ge 2$비트($|Q| \ge 4$), 비대칭 $\gamma \in (0, 1/2)$에서의 정확 무리수 곡선, 단일 요청 분산/CVaR 제약 하의 상전이 확장.
