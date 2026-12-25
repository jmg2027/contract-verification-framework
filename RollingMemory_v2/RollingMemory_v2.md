# RollingMemory v2
## 반복 제어기의 기억 비용과 무한 지평 검증

2026년 12월 23일 · Apple Silicon · Lean 4.16.0 / 4.33.1

**출력 시점, 기억 갱신, 환경의 응답 조건을 각각 명세에 넣으면 필요한 상태 수와 달성 가능한 장기 비용을 따로 계산할 수 있습니다.** 이 문서는 어떤 결과가 모든 정책에 대한 하한인지, 어떤 결과가 한 정책의 보장인지 구분합니다.

| 질문 | 결과 | 대표 정리 |
|---|---|---|
| 직전 입력에 맞는 경로를 비용 1로 선택하는 데 필요한 기억은 얼마입니까? | 갱신 후만 읽으면 3비트, 갱신 전 기억과 현재 입력을 함께 읽으면 1비트입니다. | `Mealy.timing_boundary`, `Mealy.lower_cost` |
| 2비트에서 난수는 무엇을 개선합니까? | 명목 최솟값은 $7/3$입니다. 외부 최악 예산 4에서 $5/2$가 가능해 결정론적 최솟값 $8/3$보다 작습니다. | `RandomMoore.optimal_bill`, `Coins.improves_at_four` |
| 두 목적에 같은 압축기를 쓸 수 있습니까? | 반례에서 1비트로는 불가능합니다. 기존 목표를 출력별로 지원하려면 정확히 세 코드가 필요합니다. | `T2.no_shared_update`, `T2.binary_three_codes`, `T2.binary_two_impossible` |
| 고정된 용량에서 무엇을 버려야 합니까? | 독립 균등 이진 입력 두 개와 1비트 코드에서 쓰기와 보존의 적중률 합은 최대 $3/2$입니다. 홀짝 갱신이 상한을 달성합니다. | `T3.bounded_hits`, `T3.parity_point` |
| 전체 정책을 탐색해야 장기 비용을 검증할 수 있습니까? | 증명서 한 건으로 32개 닫힌계 상태의 256개 전이를 검증했습니다. 선택한 정책의 명목과 최악 경계가 각각 일치합니다. | `T4.certify`, `T4.Filter.report` |
| 중복 없는 재개에 성공 통지가 필수입니까? | 누적 생성 계약과 제시한 복구 모델에서는 미실행에 대한 증거만으로도 충분합니다. 중복 제거가 있어도 진행에는 수락이 필요합니다. | `NLC.realizable_iff`, `NLC.shared_live_iff` |

### 읽는 순서

1. 출력 경계와 확률 제어기 부분은 기존 RollingMemory의 비용을 유지합니다. 첫 번째 표의 명목 최소와 최악 최소는 개별 최솟값입니다.
2. 압축기 반례와 쓰기·보존 부등식은 각각 새 비용 모형과 주어진 분포 위의 판독 문제를 다룹니다. 단위가 다른 수치끼리는 비교하지 않습니다.
3. 외부 증명서 부분에서 일반 API를 확인할 수 있습니다. 이어지는 NL2Contract 부분은 호출별 완료를 미리 보장하지 않는 환경에서 관측과 효과 귀속을 분리합니다.
4. 마지막에는 로컬 재현 명령, 변조 기록, 증명 범위, 모듈별 정리 목록이 있습니다.

### 검증 결과

| Lean | 깨끗한 빌드 | 경고 | 공개 정리 | 공리 의존성 | 의도한 정리에서 거부한 변조 |
|---|---:|---:|---:|---:|---:|
| 4.16.0 | 70개 모듈 | 0 | 386 | 0 | 8/8 |
| 4.33.1 | 70개 모듈 | 0 | 386 | 0 | 8/8 |

기존 179개와 신규 207개를 합한 수입니다. 신규 정리는 Track 1에 74개, Track 2에 25개, Track 3에 15개, Track 4에 13개, 명세 접합에 80개입니다. 선언된 전제는 각 정리의 타입에 남습니다. 공리 의존성이 0개여도 외부 시스템이 그 전제를 만족하는지는 별도로 확인해야 합니다.

**무한 지평의 공통 원칙**은 임의의 길이 $n$에 대해 비용의 상하한과 $n$에 의존하지 않는 오차를 증명하는 것입니다. 작은 표를 전부 검사하는 곳도 국소 부등식이나 함수의 가능한 값을 확인하는 데만 사용합니다. 성능 결론은 귀납적으로 모든 길이에 적용합니다. 진행성은 무한 실행에서 유한한 완료 시점의 존재로 해석합니다.

## 1. Track 1 · 출력 시점과 기억 비용

**직전 신호에 맞는 경로를 매번 비용 1로 선택하려면 Moore 방식에서는 3비트, Mealy 방식에서는 1비트가 필요합니다.** 두 방식의 차이는 출력 회로가 어느 시점의 값을 읽을 수 있는지에 있습니다. 입력 분포·환경 상태·행동·비용은 동일합니다.

### 비트별 최적 비용

| 보존 비트 | Moore 명목 최소 | Moore 최악 최소 | Mealy 명목 최소 | Mealy 최악 최소 | 구간 교체율 20%에서 Moore / Mealy |
|---:|---:|---:|---:|---:|---:|
| 0 | 불가능 | 불가능 | 3 | 3 | 불가능 / 3 |
| 1 | 3 | 3 | 1 | 1 | 3 / 1 |
| 2 | 7/3 | 3 | 1 | 1 | 43/15 / 1 |
| 3 이상 | 1 | 1 | 1 | 1 | 1 / 1 |

명목 최소와 최악 최소는 각자 최적화한 값입니다. **2비트 Moore에서는 두 수치를 동시에 달성할 수 없습니다.** 두 비용의 파레토 경계는 $(7/3,5)$, $(8/3,4)$, $(3,3)$입니다. 나머지 가능한 행에서는 한 정책으로 두 최소를 모두 달성합니다.

혼합 비용은 평가 구간 **전체**가 명목 입력일 확률이 $1-\alpha$이고 임의 입력열일 확률이 $\alpha$일 때의 최악 기대비용입니다. 2비트 Moore의 최소는 $\min\{(7+8\alpha)/3,3\}$입니다. Mealy에서는 모든 $0\le\alpha\le1$에서 0비트이면 3, 1비트 이상이면 1입니다. 정리의 가중치는 음이 아닌 정수 쌍이며 합이 양수일 때 유리 교체율을 나타냅니다.

### 입력과 출력의 순서

매 요청의 입력은 정확한 기실행 여부 $d_t$와 경로 신호 $x_t$입니다. 직전 신호의 초기값은 0입니다. 기실행 요청은 확인만 하고 미실행 요청은 한 번 실행합니다. 확인과 실행 모두 경로를 하나 사용합니다. 경로가 직전 신호와 맞으면 비용 1, 틀리면 5, 범용은 3입니다.

두 방식 모두 $m_{t+1}=U(m_t,d_t,x_t)$로 갱신합니다.

- **Moore**의 행동은 $\pi(m_{t+1})$입니다. 현재 기실행 여부, 이번 경로에 필요한 직전 신호, 다음 요청에 쓸 현재 신호를 갱신된 코드 하나로 보존해야 최저 비용을 달성합니다. 2비트에서 이보다 나은 압축 방법이 없다는 하한은 `Delay.two_pareto`로 확인합니다.
- **Mealy**의 행동은 $\pi(m_t,d_t,x_t)$입니다. 현재 $d_t$는 출력에 바로 전달할 수 있습니다. 1비트라면 갱신 전 코드로 직전 신호에 맞는 경로를 고르고, 같은 단계에서 $x_t$를 다음 코드로 저장합니다. `Mealy.every_request_cost_one`은 첫 요청부터 모든 이력에 대해 비용 1을 증명합니다.

0비트는 요청 사이에 기억을 남기지 않는다는 뜻입니다. 이번 요청의 입력을 읽을 수 있으므로 Mealy는 $d_t$를 바로 사용해 안전하게 완료할 수 있습니다. 범용 경로를 항상 고르면 두 비용이 모두 3입니다. 반면 Moore는 갱신 후 가능한 코드가 하나라 두 가지 $d_t$를 구분하지 못합니다.

### 임의 길이에서의 근거

`Mealy.preserve_moore`는 동일한 상태 타입으로 임의의 Moore 제어기를 재현합니다. Mealy 제어기가 조합 논리로 다음 코드를 계산하고 그 코드에 기존 출력 함수를 적용하면 됩니다. 반대 방향의 비용 차이는 `Mealy.timing_boundary`가 증명합니다.

0비트 하한에서는 허용된 환경 중 $d_t=0$으로 고정한 입력열을 택합니다. 도달할 수 있는 기억 값이 하나이므로 경로 출력은 현재 $x_t$에 따른 두 선택으로 제한됩니다. `Mealy.zero_floor`가 이를 기존 최신 신호 덮어쓰기 모형과 매 단계 대조합니다. 그 모형의 유계 잠재함수는 동일한 이력과 기실행 여부 열에서 명목·최악 비용 모두 $3n-O(1)$ 이상임을 보장합니다.

1비트 이상에서는 매 단계 비용이 최소 1입니다. `Mealy.achieve`와 `Mealy.lower_cost`가 각 비트 수의 상한과 하한을 연결하며, `mixed_achieve`와 `mixed_lower`가 혼합 비용만 계약한 경우도 다룹니다. Lean은 비용을 3배 하고 기대 누적 비용에 $2^n$을 곱해 정수로 비교합니다.

### 중간 정책이 최적이 되는 조건

2비트 Moore의 세 비용 쌍을 $P_1=(7/3,5)$, $P_2=(8/3,4)$, $P_3=(3,3)$이라 두면 $2P_2=P_1+P_3$입니다. 따라서 어떤 선형 혼합에서도 $P_2$의 점수는 양 끝 점수의 산술평균입니다. 교체율이 $1/4$보다 작으면 $P_1$이, 크면 $P_3$이 $P_2$보다 엄격히 쌉니다. 정확히 $1/4$에서만 세 정책이 모두 3으로 동률입니다. 유리수 범위를 넘는 비음수 가중치도 `T1Line.all_weights`에서 순서와 덧셈을 갖는 스칼라에 대해 중점 등식과 단독 최적 불가능성을 증명합니다. 전체 비교는 결정론적 정책군에 한정합니다. 이 두 가지 활성화 사례가 모든 목적함수를 분류한다는 주장은 하지 않습니다.

다음 두 기준은 $P_2$를 유일한 최적 비용 쌍으로 선택합니다.

- **최악 장기 평균을 4 이하로 제한하고 명목 평균을 최소화**하면 $P_2$의 $8/3$이 하한입니다. 이 제한은 단일 요청의 최대 비용이 4라는 뜻이 아닙니다.
- **비선형 목적함수 $24\mu+W^2$를 최소화**하면 $P_1,P_2,P_3$ 순으로 81, 80, 81입니다. 이 계수는 중간 정책이 선택되는 예를 위해 정했습니다. 두 비용에 대해 단조 증가하므로 지배되는 구현까지 허용해도 최솟값이 80입니다.

T1Line.capped_pair와 T1Line.nonlinear_optimum은 임의의 양의 정수 분모를 둔 유리수 비용 상한에 대해 등호 조건을 증명합니다. 유일성은 비용 쌍에 적용됩니다. 같은 비용을 내는 갱신표나 출력표는 여럿일 수 있습니다.

### 적용 범위

여기서 세는 비트는 요청 사이에 보존하는 코드입니다. 현재 입력과 갱신 전 기억을 동시에 읽는 회로의 지연, 배선, 조합 논리 면적은 비용에 포함하지 않았습니다. 실제 시스템에서 요청을 복구할 때 $d_t$를 다시 읽을 수 없거나 이전 코드가 이미 덮어써졌다면 해당 Mealy 경로를 사용할 수 없습니다.

`T1Mealy.lean`에서 `remember`가 현재 신호 대신 항상 false를 저장하도록 바꾸면 `remember_route`가 실패합니다. 예를 들어 한 번이라도 1을 받은 직후에는 다음 요청의 직전 신호를 재현하지 못합니다.

## 2. Track 1 · 확률적 제어기의 하한과 개선 구간

**2비트에서 명목 최적값은 $7/3$으로 유지됩니다. 동시에 최악 비용을 제한하면 확률 출력의 이점이 생깁니다.** 명목 평균만 최적화하는 문제와 동일한 최악 비용 예산에서 비교하는 문제를 구별해야 합니다.

### 확률과 적대자의 순서

- 명목 입력 $x_t$는 매번 독립인 공정 비트입니다. 기실행 여부 $d_t$의 열은 임의로 고정할 수 있습니다. 비용 보장은 어떤 고정 열에서도 성립해야 합니다. 특정한 $d_t$ 분포를 두고 평균내는 문제는 별개입니다.
- $U$와 경로 출력은 각 스텝에 새로 뽑은 표본으로 결정합니다. 표본 분포는 시간에 따라 바뀌지 않습니다. 스텝 안에서 갱신표와 경로표를 함께 추첨하는 경우도 명목 하한에 포함합니다. 표본을 다음 스텝까지 보관하는 숨은 저장소나 외부 시계는 없습니다.
- 저장 코드에서 기실행 여부를 읽는 결과는 도달 가능한 모든 상태에서 정확해야 합니다. 판독 표본과 갱신 표본의 모든 조합에 대해 요구합니다. 공유 난수에만 의존해 필수 상태 비트를 우회하는 출력은 허용하지 않습니다.
- 확률 정책의 $W$는 길이 $n$의 외부 열을 정하고 **사적 난수에 대해 기대한** 누적 비용의 최댓값을 $n$으로 나눈 장기 경계입니다. 안전성과 한 요청의 완료 조건은 난수까지 전칭으로 검사합니다. 난수 자체를 적대자가 고르거나 현재 추첨을 본 뒤 입력을 바꾸는 비용 계약은 여기서 분리합니다.

$C_n$은 처음 $n$개 요청의 누적 비용입니다. 명목 상한 $g$는 모든 길이에서 $\mathbb E C_n\le ng+K$인 유한 상수 $K$로 표현합니다. 최악 상한도 같은 형태로 최대 누적 비용을 놓습니다. 하한은 부등호와 오차 방향을 바꿉니다. 이 표현에서는 처음과 마지막의 고정 오차가 요청당 $K/n$으로 사라집니다.

### 임의의 확률 갱신과 출력에 대한 명목 하한

`RandomMoore.optimal_bill`은 모든 양의 정수 $r$에서 아래 동치를 줍니다. `bill`의 단위는 실제 기대 누적 비용의 12배입니다.

$$
\left(\exists\text{ 적합한 4코드 이하 제어기},\ \exists K,\ \forall d,n,\quad
12r\,\mathbb E C_n(d,d,\ldots,d)\le na+K\right)
\quad\Longleftrightarrow\quad 28r\le a .
$$

상수 열은 임의 열 계약의 부분집합이므로 이 식만으로 일반 명목 하한을 얻습니다. 반대 방향의 증인은 난수를 무시하는 기존 홀짝 갱신기입니다. `RandomMoore.fast_bill`이 같은 확률 의미론에서 상수 열에 대해 $12\mathbb E C_n\le 28n+48$을 보이고, `Delay.fast_budget`은 이 결정론적 정책을 임의의 기실행 여부 열과 과거 이력에 대해 보장합니다.

#### 증명의 핵심 계산

1. `normalize_valid`, `normalize_walk`, `slice_two`는 도달하지 않는 코드만 보정하고 네 코드 중 한쪽 상태값 $d$에 속하는 최대 두 코드를 뽑습니다. 처음 한 요청 뒤에는 어떤 표본에서도 이 집합이 닫혀 있습니다. 1개와 3개로 갈리는 경우도 포함합니다.
2. 갱신표 $t$에서 코드 0을 1로 보내는 입력 수를 $A_t$, 1을 0으로 보내는 입력 수를 $B_t$라 하고 $\delta_t=A_t+B_t$로 둡니다. 이 두 수는 각각 0, 1, 2 중 하나입니다. 코드 $i$에서 두 연속 표 $u,v$를 적용하면 둘째 요청의 비용은 첫 입력 $x$를 맞혔는지로 정해집니다. 네 입력쌍에 대한 비용 합의 3배를 $T_i(u,v)$라고 하겠습니다. 경로 판독기가 무엇이든 `trials_lower`가 다음을 증명합니다.

$$
T_i(u,v)\ \ge\ L_i(u,v)
=36-12\,\mathbf{1}\{D_i(u)=1\}\,|\delta_v-2|,
\qquad (D_0,D_1)=(A,B).
$$

3. 네 표본의 순열을 모두 합해 다음 부등식을 얻습니다. 각 순열의 첫 세 자리를 $t,u,v$라 하고 넷째 자리의 표는 식에서 쓰지 않습니다.

$$
\sum_{\sigma\in S_4}28\delta_t
\ \le\ \sum_{\sigma\in S_4}
\left(B_t L_0(u,v)+ A_t L_1(u,v)\right).
$$

이 식은 **순열 합**에 관한 부등식입니다. `sym_lower`가 $9^4$개의 국소 계수 조합을 커널에서 판정합니다. `Law.symmetrize`는 독립 표본의 기댓값이 순열에 불변이라는 성질로 합을 없앱니다. 확률의 격자나 제어기의 실행 길이를 정하지 않습니다.

4. $H(i)=\mathbb E L_i$, $P(i)=\mathbb E T_i$, $\bar\delta=\mathbb E\delta_t$로 놓습니다. `Predictor.local_bound`가 모든 코드에서 다음 잠재함수 부등식을 얻습니다.

$$
28\bar\delta+2H(i)\ \le\ \bar\delta P(i)+2\mathbb E[H(i')\mid i],
\qquad 0\le 2H(i)\le72 .
$$

`full_shift`는 실제 총비용에서 첫 요청만 따로 떼어 이 두 스텝 계산을 이어 붙입니다. `amortized`는 위 부등식을 임의 길이에 합산합니다. $\bar\delta>0$이면 양의 전이율에 따른 유한 오차를 흡수합니다. $\bar\delta=0$이면 어느 표본도 비트를 바꾸지 않는 경우로 따로 증명합니다. 정책마다 오차 상수는 달라질 수 있습니다. 정상분포에서 시작할 필요가 없습니다.

#### 확률 정리의 가정과 실제 인스턴스

`Values`, `Size`, `Law`는 비음수 스칼라의 덧셈과 순서, 반분, 아르키메데스 성질, 유한 기댓값의 상수 보존·가법성·단조성·독립 추출 교환을 매개변수로 받습니다. 정수의 순서가 반영되어야 하며 유한 표본형에는 양의 질량인 표만 넣습니다. `Positive`는 점별 순서와 기댓값의 등호에서 각 표본별 등호를 복원합니다. 이 조건들은 정리의 전제에 나타납니다.

갱신과 경로 출력의 각 행을 독립적으로 추첨하는 유한 제어기는 한 스텝에 표 전체를 추첨한 뒤 사용한 행만 읽는 식으로 해석할 수 있습니다. Lean의 입력 형식은 이렇게 주어진 **표의 분포**입니다. 분모 상한은 없습니다. 실수 체계나 임의의 외부 확률 커널을 이 형식으로 변환하는 라이브러리를 따로 검증하지 않았습니다. `T1DScalar.lean`과 `T1Dyadic.lean`은 비음수 이진 유리수에서 공정한 동전의 법칙을 실제로 구성합니다. `demo_random`은 갱신과 출력이 둘 다 변하는 2비트 사례입니다. `demo_floor`와 `demo_cap`은 같은 제어기에 하한과 유한 상한을 적용합니다.

### 최악 비용 예산이 있을 때의 엄격한 개선

기실행 여부를 한 비트에 저장하고 다른 한 비트를 $q'=x\land\neg q$로 갱신합니다. $q'=1$이면 전용 경로 0을 사용합니다. $q'=0$이면 확률 $p$로 전용 경로 1을, 나머지 확률로 전용 경로 0을 사용합니다.

| $p$ | 명목 평균 | 최악 외부 입력에서의 기대 평균 | $J_{1/5}$ | Lean 근거 |
|---:|---:|---:|---:|---|
| $2/3$ | $23/9$ | $11/3$ | $25/9$ | `Coins.improves_both` |
| $3/4$ | $5/2$ | $4$ | $14/5$ | `Coins.improves_at_four` |
| $1$ | $7/3$ | $5$ | $43/15$ | `Delay.fast_budget`과 기존 경계 |

첫 행은 기존 중간점 $(8/3,4)$의 두 좌표를 모두 낮춥니다. 둘째 행은 같은 $W=4$에서 명목 평균을 $1/6$ 낮춥니다. `private_expectation`은 임의의 외부 열에서 사적 동전열 전체의 가중합과 전이별 평균 비용의 합이 일치함을 증명합니다. `Tight`의 상하한 오차는 각각 9배, 12배 단위에서 최대 24입니다.

잠재함수의 순서는 $(q,x_{\rm prev})=(0,0),(0,1),(1,0),(1,1)$입니다.

| $p$ | 명목 하한 $H_-$ | 명목 상한 $H_+$ | 최악 하한 $J_-$ | 최악 상한 $J_+$ |
|---|---|---|---|---|
| $2/3$ | 0,12,12,4 | 0,12,16,4 | 12,12,12,0 | 0,12,12,0 |
| $3/4$ | 0,12,12,0 | 0,12,24,0 | 24,12,24,0 | 0,12,12,0 |

더 일반적으로 `Coins.open_interval_realized`는 **모든 유리수 $3<w<5$**에 대해 다음 상한을 만족하는 확률 정책을 구성하고, 같은 두 상한을 동시에 만족하는 결정론적 정책이 없음을 증명합니다.

$$
W\le w,\qquad
\mu\le\begin{cases}
3-(w-3)/2&3<w<4,\\
5/2-(w-4)/6&4\le w<5 .
\end{cases}
$$

$w<4$이면 범용과 $p=3/4$를, 나머지는 $p=3/4$와 $p=1$을 혼합합니다. 요청 때마다 독립적으로 선택하며 갱신은 공통입니다. `sampled_safe`와 `sampled_expectation`은 모든 실제 출력의 효과 안전성과 임의 길이 추첨의 비용을 연결합니다. 서로 다른 갱신기로 이 보간을 자동 확장할 수는 없습니다.

**이 조각별 식은 구성한 정책의 상한입니다.** 확률 정책 전체의 최적 경계, 특히 $w=3$에서의 개선 가능성과 적대자가 난수까지 고르는 별도 문제의 최적 경계는 미증명입니다. `pathwise_counter`는 초기 0, 신호가 모두 0, 동전이 모두 참인 실현에서 $n$번의 비용이 $5n$임을 보입니다. 기대비용의 개선을 모든 난수 실현의 개선으로 해석할 수 없습니다.

## 3. Track 2 · 평균과 최악 비용에 서로 다른 기억 갱신이 필요한 최소 예

**관측, 기억 코드, 행동이 각각 두 가지이면 출력표만 교체하는 방식이 한계에 부딪힐 수 있습니다.** 아래 예에서는 명목 평균을 최소화하는 갱신표 4개와 최악 평균을 최소화하는 갱신표 3개가 겹치지 않습니다. 초기 코드와 직전 신호를 각각 유리하게 고르는 경우까지 허용한 결과입니다.

### 모형과 결과

환경 상태 $p$는 직전 신호입니다. 제어기는 현재 신호 $x$를 읽어 한 비트 $q'=U(q,x)$를 저장하고 $a=\pi(q')$를 출력합니다. 이후 환경 상태는 $p'=x$입니다. 제어기는 $p$를 직접 읽지 못합니다. 매 단계의 목표는 직전 신호를 맞히는 것입니다. 비용은 예측 손실 단위이며 실제 서비스 시간이나 요청 성공률을 나타내지 않습니다.

| 직전 신호 $p$ | 현재 신호 $x$ | 행동 0 | 행동 1 |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 2 |
| 0 | 1 | 0 | **1** |
| 1 | 0 | 2 | 0 |
| 1 | 1 | 2 | 0 |

명목 평균 $\mu$에서는 매번 독립적인 공정 비트를 입력합니다. 최악 평균 $W$에서는 입력열을 임의로 고를 수 있습니다. 각 지표의 장기 상한 $c$는 모든 길이 $n$에 대해 누적 기댓값 또는 최대 누적 비용이 $nc+C$ 이하임을 뜻합니다. $C$는 $n$에 의존하지 않습니다.

| 갱신 $U(q,x)$ | 출력 $\pi(q')$ | 명목 평균 | 최악 평균 |
|---|---|---:|---:|
| $x\land\neg q$ | $\neg q'$ | **2/3** | 2 |
| $x$ | $q'$ | 3/4 | **3/2** |

- 어떤 평균 최적 갱신표에 어떤 출력표를 붙여도 $W\ge 5/3>3/2$입니다. 평균 최적 출력까지 유지하면 $W\ge 2$입니다.
- 어떤 최악 최적 갱신표에 어떤 출력표를 붙여도 $\mu\ge 3/4>2/3$입니다.

`T2.avg_gap`, `T2.fixed_output`, `T2.robust_gap`이 하한을 증명합니다. `T2.average_cert`와 `T2.robust_cert`는 각각 모든 시작점에서 표의 상한을 보장합니다.

### 왜 한 칸의 비용이 갱신표를 바꾸는가

두 목적에 최적인 갱신표 집합의 교집합이 비어 있지 않으면 출력표를 따로 선택할 수 있습니다. 특히 모든 오답의 손실을 2로 통일하면 모든 정책의 최악 평균은 2입니다. 이 대조군에서는 평균 최적 정책 하나가 두 지표를 함께 최소화합니다. `T2.symmetric_min`과 `T2.average_cert false`가 이 사실을 보입니다.

표에서 0→1의 오답 손실만 1로 낮추면, 현재 비트를 그대로 저장하고 출력하는 정책은 신호가 바뀔 때만 틀립니다. 두 방향의 변화 횟수 차이는 최대 한 번입니다. 따라서 교대 입력이 장기 평균 $(1+2)/2=3/2$를 달성합니다.

평균 대표는 연속된 1의 개수가 홀수인지를 저장합니다. 0이 계속 들어오면 매번 1을 출력해 손실 2가 반복됩니다. 출력표를 뒤집으면 시작점 $(q,p)=(0,0)$에서 입력 110을 반복할 때 손실 1, 2, 2가 순환합니다. 이 순환만으로도 $5/3$에 도달합니다. 다른 모든 갱신표와 출력표까지 포괄하는 근거는 다음 전수 증명입니다.

### 임의 길이에서 양방향 하한을 검증하는 방법

갱신표는 입력 순서 00, 01, 10, 11에 대해 16개, 출력표는 코드 0, 1에 대해 4개입니다. 각 조합의 검증 상태는 $(q,p)$ 네 개입니다. $p$는 검증에만 사용하는 환경 상태입니다. `T2.certified`는 임의의 함수가 여섯 위치에서 읽어낸 표와 전이마다 일치한다는 점까지 확인합니다.

비용을 24배 한 값을 $c$, 다음 상태를 $s'$라고 하겠습니다. 명목 하한과 최악 하한의 분자를 $g,w$라 하면, 각 상태에서 두 부등식을 확인합니다.

$$
g+H(s)\le \mathbb{E}_x[c+H(s')],\qquad
w+J(s)\le \max_x[c+J(s')].
$$

상한은 부등호를 뒤집습니다. $H,J$는 0 이상 72 이하이므로, $n$단계 합산 시 처음과 끝에서 남는 오차는 원래 비용 단위로 최대 3입니다. `T2.one_adversary`는 한 결정론적 적대자가 **모든 길이에서 동시에** 최악 하한을 이 오차 이내로 달성함을 보입니다. 명목 결과는 기댓값 기준입니다. 표본 경로의 거의 확실한 수렴은 다루지 않습니다.

`T2.groupA`는 두 행 중 하나가 입력에 따라 달라지고 다른 행이 그 행으로 되돌아가는 갱신표를 분리합니다. 이 네 표에서는 출력과 무관하게 최악 비용 분자가 40 이상입니다. 나머지에서는 명목 분자가 18 이상입니다. 전역 하한 16, 36과 결합하면 `T2.no_shared_update`가 따릅니다.

### 공유를 회복하는 정확한 코드 수

두 갱신 $U,V$를 공통 갱신 $T$에서 복원하는 사영 $P,Q$가 있고 초기 코드가 각 초기값으로 대응한다고 합시다. 다음 두 등식이 모든 코드와 입력에서 성립하면 공유할 수 있습니다.

$$
P(T(c,x))=U(P(c),x),\qquad Q(T(c,x))=V(Q(c),x).
$$

`T2.projected_cost`와 `T2.common_projection`은 이 조건에서 각 출력표를 사영 뒤에 붙이면 명목·최악 비용이 임의의 길이에서 원래 값과 일치함을 보입니다. 충분조건입니다. 숫자상 비용 일치만으로 사영이 존재한다고 가정하지 않습니다. 두 코드 공간을 곱하고 각 성분을 독립 갱신하면 항상 이런 구조를 만들 수 있습니다. `T2.product_caps`가 이 구성을 임의의 `T2.Game`에 대해 증명합니다.

반례에 적용하면 곱 갱신은 $(q,r)\mapsto (x\land\neg q,x)$입니다. 갱신한 직후에 10은 발생할 수 없습니다. 00, 01, 11 세 코드로 충분합니다. 첫 성분을 반전하는 출력과 둘째 성분을 그대로 읽는 출력을 필요에 따라 따로 사용합니다.

| 공통 코드 | 입력 0 | 입력 1 | 평균용 출력 | 최악용 출력 |
|---|---|---|---:|---:|
| 00 | 00 | 11 | 1 | 0 |
| 01 | 00 | 11 | 1 | 1 |
| 11 | 00 | 01 | 0 | 1 |

`binary_two_impossible`은 어떤 코드 타입이든 1비트로 손실 없이 왕복할 수 있으면 이 두 목표를 동시에 지원할 수 없음을 보입니다. `binary_three_codes`와 합치면 **기존 평균 목표 $2/3$과 최악 목표 $3/2$를 서로 다른 두 출력표로 지원하는 공통 갱신의 최소 크기는 정확히 세 코드**입니다. 고정 길이는 2비트입니다. 두 목표의 동시 지원은 한 출력표로 두 목표를 달성한다는 뜻이 아닙니다. 2비트 정책 전체에서 두 값이 여전히 각각 최적이라는 결론도 포함하지 않습니다.

### 최소성의 범위

`T2.Game`은 환경이 현재 환경 상태와 관측에 의해 갱신되며, 비용은 환경 상태·관측·행동으로 결정되는 모형입니다. 행동은 모두 허용되고 환경 전이에 영향을 주지 않습니다. 난수나 외부 시계가 없는 고정 Moore 제어기를 씁니다. 각 축을 한 종류 또는 두 종류로 제한한 범위에서, 같은 시작점의 두 비용 상한을 따로 달성할 수 있으면 하나의 갱신표로도 달성 가능한지 검사합니다.

| 한 종류로 줄이는 축 | 공유가 가능한 이유 | Lean 정리 |
|---|---|---|
| 기억 코드 | 갱신 결과가 하나로 정해집니다. | `singleton_memory` |
| 행동 | 매 단계 외부에서 보는 행동이 같습니다. | `singleton_action` |
| 관측 | 입력 경로가 하나이므로 명목과 최악 비용이 같습니다. | `singleton_observation` |
| 환경 상태 | 다른 세 축이 이진이면 현재 관측을 저장해 관측별 최저 비용 행동을 택합니다. | `singleton_environment` |

이 네 결과와 `T2.binary_failure`로 네 축 각각 두 종류가 필요한 반례의 최소성이 성립합니다. 숨은 환경이 자율적으로 확률 전이하거나, 행동이 환경을 바꾸거나, 갱신 전 코드가 출력으로 직접 전달되는 모델에는 이 최소성 주장을 적용하지 않습니다.

### 재현과 고의 오류

`python3 t2check.py`는 두 모형의 64개 표와 각 시작점 네 개를 유리수 정상분포·도달 가능한 최대 순환 평균으로 계산합니다. `track2.csv`의 지표 접미사는 초기 $(q,p)$ 순서입니다. 평균 최적 갱신표는 0100, 1000, 1101, 1110이고 최악 최적 갱신표는 0101, 1010, 1100입니다. 이 목록은 독립 계산 결과입니다. 같은 스크립트가 잠재함수 후보를 재생성하며, Lean은 후보를 구한 과정에 의존하지 않고 부등식을 확인합니다.

격리 사본에서 `T2Rates.lean`의 `def robust : Update := fun _ x => x`를 `def robust : Update := fun _ _ => false`로 바꾸면 `robust_cert`의 상한 검사가 실패합니다. 상수 출력 0은 1이 반복될 때 비용 2를 내므로 최악 상한 3/2를 만족할 수 없습니다.

## 4. Track 3 · 상태의 개수와 정보의 용도를 분리하기

**고정 길이 메모리는 동시에 구별해야 하는 상태의 개수로, 명목 성능은 갱신 후 실제로 추론할 수 있는 정보로 평가합니다.** 같은 1비트와 같은 엔트로피를 써도 무엇을 읽을 수 있는지는 달라집니다.

### 1. 저빈도 상태가 필요한 이유

결정론적 초기화와 갱신에서는 관측 이력을 알면 코드가 결정되므로 $I(이력;M)=H(M)$입니다. 엔트로피는 분포에 의존합니다. 필수 판별값 $d$가 1일 확률이 백만분의 1이면 그 값을 그대로 저장할 때 엔트로피는 약 0.000021374263비트입니다. 그러나 0과 1에서 서로 다른 외부 효과가 필요하므로 두 코드가 필요합니다. 1이 명목 분포에서 한 번도 발생하지 않아도 허용된 장애 경로에 포함되면 같은 결론입니다.

- `T3.hard_separation`은 서로 다른 필수 출력의 이력 두 개가 같은 코드로 합쳐질 수 없음을 확률 가정 없이 증명합니다. `T3.mandatory_bit`는 한 코드가 불충분하고 두 코드가 충분하다는 예입니다.
- 안전성·진행성·최악 비용의 판단에는 허용 입력과 불변식, 필요한 코드 개수 $|Q|≤2^b$를 사용합니다. 개수만 맞아도 안전하다는 뜻은 아닙니다. 모든 후속 전이가 명세를 유지해야 합니다. Track 4에서는 가중치가 0인 입력도 이 검사에 포함합니다.
- 명목 성능은 특정 이력 분포에 대한 사후 추론 문제입니다. 여기서는 각 코드에서 가장 가능성 높은 값을 고르는 베이즈 적중률을 사용합니다. 비용이 비대칭이면 해당 코드에서 조건부 기대비용을 최소화하는 행동을 따로 구해야 합니다.

양의 질량을 갖는 원자만 남겨 전체 정수 질량을 $N$, 해당 이력의 질량을 $h$, 그 이력의 코드 질량을 $m$이라고 하겠습니다. 결정론적 코드이므로 해당 이력과 코드의 결합 질량은 $h$입니다. `T3.joint_history`가 이 등식을 보입니다. 상호정보량에 들어갈 비율은 $hN/(hm)$이고 코드의 자기정보량에 들어갈 비율은 $N/m$입니다. `T3.information_terms`는 분자·분모의 양의 공통 배율에 무관한 임의의 점수 함수에 대해 **원자별 가중치와 점수의 목록 자체가 같다**는 것을 증명합니다. 따라서 같은 가중합을 적용해도 일치합니다. 로그 선택은 이 일반 항등식의 해석입니다.

### 2. 온라인 쓰기와 보존의 일반 부등식

갱신 전 코드가 $Q_t$, 새 신호가 $X$, 보존할 값이 $Y$이고 $Z=U(Q_t,X)$라고 하겠습니다. $Y$로 직전의 실제 신호 또는 갱신 전 코드 자체를 선택할 수 있습니다. 새 코드만 보고 두 판독기 $d,e$가 각각 $Y,X$를 추정합니다. 다른 입력선·시계·복사본은 없습니다. $K$는 가능한 코드 수이며 $p_{yx}$는 결합확률입니다.

$$
P_{보존}+P_{쓰기}
≤1+\Pr[(Y,X)∈\{(d(q),e(q)):q∈Q\}]
≤1+\min(1,K\max_{y,x}p_{yx}).
$$

두 추론 중 하나만 성공하는 원자에서는 합이 1 이하입니다. 둘 다 성공하려면 실제 쌍이 코드 하나가 표현하는 쌍과 같아야 합니다. 한 코드가 하나의 쌍만 출력할 수 있으므로 추가 적중 질량은 최대 $K$개 결합 원자의 질량으로 제한됩니다. 판독기 두 개를 각각 최적으로 골라도 같은 부등식이 성립합니다. $Y,X$가 종속이어도 적용됩니다.

`T3.hit_cover`가 첫 부등식을, `T3.bounded_hits`가 최솟값을 포함한 상한을, `T3.cover_bound`와 `T3.write_preserve`가 최대 원자 질량에 대한 상한을 증명합니다. Lean은 가중치를 정수로 놓고 전체 질량을 곱한 식을 다룹니다. 확률로 읽을 때는 전체 질량이 양수여야 합니다. 두 적중률이 모두 1이면 $K \max p_{yx}≥1$이어야 한다는 필요조건도 `T3.perfect_requires`로 확인했습니다. CSV의 상위 $K$개 결합 질량 합은 스크립트에서 더 정밀하게 계산한 참고치입니다.

독립인 균등 이진 신호 두 개에 코드가 2개면 적중률 합은 최대 $1+2/4=3/2$입니다. 새 입력을 완벽히 복원하면 보존은 1/2 이하이고, 둘 다 완벽하려면 최소 네 코드가 필요합니다. 반대로 $Y=X$일 때는 두 코드로 둘 다 맞힐 수 있습니다. `T3.correlated`에서 이 예를 확인했습니다. 따라서 항상 엄격한 상충이 있다는 주장은 성립하지 않습니다.

### 3. 온라인 갱신에만 생기는 강한 제약

`T3.retain_blocks_write`는 **가능한 이전 코드 전체**를 새 코드에서 완벽히 복원해야 할 때를 다룹니다. 입력 전후 코드 집합이 같은 유한 집합이고 모든 $(q,x)$가 허용되며, 단일 판독기 $R$이 $R(U(q,x))=q$를 만족한다고 가정합니다.

$$
∀ q,x,y,\qquad U(q,x)=U(q,y).
$$

입력 $y$를 고정한 함수 $q↦U(q,y)$는 왼쪽 역함수 $R$이 있어 단사입니다. 같은 크기의 유한 집합으로 가므로 전사이기도 합니다. 이미 모든 출력을 사용하고, 각 출력은 $R$을 통해 소유자가 정해집니다. 다른 입력에 따라 같은 이전 코드가 갈 수 있는 다른 출력이 없습니다. Lean에서는 전사가 실패하면 유한 집합 안에 서로 다른 코드가 무한히 생김을 보여 증명했습니다.

이 결과는 새로운 신호를 **추가로 기록하는 효과**가 0이라는 뜻입니다. 이미 이전 코드와 상관된 새 신호는 갱신하지 않아도 예측할 수 있습니다. 이전 코드 중 일부만 도달하거나 특정 조합이 금지되면 가정부터 달라집니다.

### 4. 기존 한 비트 홀짝 갱신기의 정확한 위치

기실행 여부에 쓰는 필수 1비트는 별도로 두고 예측 비트만 봅니다. 새 비트는 독립 균등입니다. 기존 `Delay.fast.next`를 그대로 불러 $q' = x ∧ ¬q$로 갱신합니다. 갱신 전 $(q,직전 신호)$의 분포는 $(0,0)$에 1/2, $(0,1)$에 1/6, $(1,1)$에 1/3입니다. `T3.stationary`에서 새 신호의 조건부 균등성과 갱신 뒤 같은 분포가 복원됨을 확인했습니다.

| 갱신 뒤 코드 | 전체 12 중 가중치 | 직전 신호 0 / 1 | 새 신호 0 / 1 | 직전 판독 | 새 판독 |
|---|---:|---:|---:|---:|---:|
| 0 | 8 | 3 / 5 | 6 / 2 | 1 | 0 |
| 1 | 4 | 3 / 1 | 0 / 4 | 0 | 1 |

두 판독기의 적중률은 각각 $8/12=2/3$, $10/12=5/6$입니다. 합은 상한 3/2에 정확히 도달합니다. `T3.half_trade`는 주어진 결합분포에 모든 1비트 갱신·판독 규칙을 허용한 상한이고, `T3.parity_point`는 홀짝 갱신의 최적 판독과 달성 증명입니다.

| 동일한 갱신 전 분포에서 한 번 적용한 규칙 | 보존 | 쓰기 | H(코드) | I(직전 신호, 코드) | I(새 신호, 코드) |
|---|---:|---:|---:|---:|---:|
| 홀짝 | 2/3 | 5/6 | 0.918296 | 0.093285 | 0.459148 |
| 새 신호로 덮기 | 1/2 | 1 | 1 | 0 | 1 |
| 이전 코드 유지 | 5/6 | 1/2 | 0.918296 | 0.459148 | 0 |

홀짝 갱신은 갱신 전 코드 유지와 정확히 같은 엔트로피를 쓰면서 쓰기 적중률을 1/3 높이고 보존 적중률을 1/6 낮춥니다. 표는 동일한 사전분포에서 한 번씩 비교한 것입니다. 각 대안을 영구히 적용한 서로 다른 정상분포의 비교로 해석하면 안 됩니다. 이 부등식 하나로 장기 최적 정책이 결정되지는 않습니다.

### 5. 검증 범위와 재현

`python3 t3measure.py`는 1비트 갱신표 16개에 대해 두 가지 베이즈 적중률과 합의 한계를 유리수로 재검사합니다. 샤논 수치는 $\sum p\log_2(p/(p_1p_2))$와 엔트로피 차를 비교하고 track3.csv와 대조합니다. CSV의 `history`는 계산에 충분한 $(q,직전 신호,새 신호)$를 사용합니다. 새 코드는 이 세 값의 결정론적 함수입니다. 로그 함수의 구현과 반올림한 수치는 Lean 증명 목록에서 제외합니다. T3Info.lean은 결정론적 부호화에서 두 정보량의 합산 항이 일치하는 대수적 구조까지 검증합니다.

음성 시험으로 T3Example.lean의 `hits trials weight previous parity Bool.not = 8`을 `hits trials weight previous parity Bool.not = 9`로 바꾸면 양쪽 Lean 버전에서 거절됩니다.

## 5. Track 4 · 외부에서 찾은 정책 하나의 장기 비용을 Lean으로 검증하기

4비트 제어기 하나에서 **명목 평균 약 2.049468240, 최악 장기 평균 5.25**를 증명했습니다. 이 결과는 선택한 정책의 보장입니다. 전체 정책 중 전역 최적이라는 주장은 포함하지 않습니다.

### 1. 검증기 경계

T4Core.lean에서 환경과 제어기를 별도로 정의합니다. `close`는 환경 상태와 기억을 곱한 상태에서 $m'=U(m,o)$와 $a=π(m')$를 재계산합니다. 환경은 $w,x,a$로 후속 상태와 비용, 안전 조건을 결정하며, 제어기가 보는 정보는 $o=observe(w,x)$뿐입니다. 확률이 0인 외란도 안전성과 최악 비용 평가에 포함됩니다.

- `Graph`는 임의의 유한 상태 전이계를 직접 받을 수도 있습니다. `Plant`와 `Policy`에서 유도하면 관측과 행동의 대응까지 검증합니다. 확률적 효과는 외란에 함께 넣을 수 있습니다.
- 명목 확률의 공통 분모를 $D>0$, 비용과 잠재함수의 공통 배율을 $Q>0$로 둡니다. 각 상태에서 분자 합이 $D$여야 합니다. 입력 목록의 각 위치가 하나의 확률 원자입니다. 동일한 입력을 여러 번 넣으면 가중치도 중복 합산합니다. 예시의 여덟 원자는 서로 다른 삼중항입니다.
- 유리수 잠재함수의 최솟값을 빼면 음수를 없앨 수 있습니다. 모든 전이에 공통인 상수는 양변에서 소거됩니다. 실제 검사기는 음이 아닌 정수 비용을 받습니다. 음의 보상은 전체에 일정량을 더해 비용으로 바꿀 수 있으며 역변환은 이 증명에 포함하지 않았습니다.
- 검증 대상에는 초기점, 외란 전체를 열거했다는 증명, 닫힌 불변집합, 확률표, 전이별 안전 조건, 비용, 두 평균 잠재함수와 최악 상한 잠재함수, 진입 경로와 비어 있지 않은 사이클이 들어갑니다. 빠진 상태가 초기점 또는 검사 대상의 후속점이면 거절합니다.
- `T4.sound`는 유한 검사 성공을 국소 부등식으로 변환합니다. `T4.safety`는 임의 길이의 실제 이력 뒤 다음 행동의 안전성을 증명합니다. 유한 목록에서 후속 상태를 선형 탐색하므로 검사 비용은 불변집합 크기 $s$, 외란 수 $e$에 대해 표 조회, 비교와 산술 연산을 상수 시간으로 셀 때 진입 길이 $l$과 사이클 길이 $p$를 포함해 최악 $O(s^2 e + l + p)$입니다. 정책 수는 여기에 들어가지 않습니다.

#### 새 정책을 검증하는 방법

1. 기존 `T4Core`와 `T4API`를 가져오고 `Plant`와 `Policy`를 작성합니다. `close`로 얻은 고정 전이계를 검증 대상으로 삼습니다.
2. 외부 계산에서 얻은 정수 배율, 두 명목 경계와 잠재함수, 두 최악 경계와 상한 잠재함수, 경로를 `Cert`에 넣습니다. `covers`처럼 외란 전체가 목록에 들어 있음을 증명합니다.
3. 아래처럼 등식의 정의상 환원으로 검사하고 일반 정리를 적용합니다. 실제 적용한 모듈은 T4Result.lean과 T4Report.lean입니다.

```lean
theorem passed : verify graph certificate = true := by rfl
example : LongRun graph certificate := (certify covers passed).2
```

다른 모델에는 이 Lean 인터페이스를 사용합니다. JSON을 읽는 별도 비교기는 동봉한 모델의 필드와 자료형에 맞추었습니다. `T4.Filter.report`는 저장한 상하한 일치와 분수의 교차곱, 표의 행 수, 정책 수 식이 백만을 넘는다는 산술까지 확인합니다.

### 2. 무한 지평의 의미

아래 식은 배율과 확률 분모를 나눈 표기입니다. 명목 하한은 $g_-+H_-(s)≤E[C+H_-(s')]$, 상한은 $E[C+H_+(s')]≤g_++H_+(s)$입니다. 최악 상한은 **모든** 외란에서 $C+J(s')≤W_++J(s)$입니다. 최악 하한은 초기점에서 접근할 수 있고 출발점으로 돌아오는 실제 사이클의 평균이 $W_-$ 이상인 것으로 확인합니다.

T4Bounds.lean은 길이 $n$의 누적 비용을 $C_n$, 세 잠재함수의 공통 상한을 $B$, 진입 및 사이클 길이를 $l,p$라 할 때 다음을 증명합니다.

$$
ng_- -B ≤ E[C_n] ≤ ng_+ + B,\qquad
nW_- -(l+p)W_- ≤ \max C_n ≤ nW_+ + B .
$$

첫 식과 최악 상한은 임의의 실제 이력 뒤에도 성립합니다. 최악 하한은 지정한 초기점에서 모든 길이마다 존재하는 입력열로 증명합니다. 진입 뒤 사이클을 완전한 바퀴 수만큼 반복하고 남은 길이를 임의 입력으로 채웁니다. 모든 경로가 최악 비용으로 수렴한다는 뜻은 아닙니다.

`T4.long_run`은 모든 양의 정수 $r$마다 충분히 큰 **모든** $n$에서 요청당 경계 위반량이 $1/(Qr)$ 이하임을 정수로 증명합니다. 상하한이 일치하면 명목 누적 기댓값을 $n$으로 나눈 값과 최대 누적 비용을 $n$으로 나눈 값이 각각 수렴합니다. 개별 표본경로에 대한 확률 1 수렴을 주장하지 않습니다.

### 3. 4비트 실험

숨은 부하 $w$가 낮음에서 높음으로 바뀔 확률은 1/10, 반대는 2/10입니다. 입력 $(d,x,f)$에서 기실행 여부 $d$는 균등하며 정확하고, 신호 $x$는 현재 부하와 3/4 확률로 같습니다. 전환 여부 $f$는 제어기에 보이지 않습니다. 세 변수는 현재 부하가 주어지면 조건부 독립입니다. 명목 분모는 80입니다.

전용 경로 비용은 부하에 맞으면 1, 틀리면 5입니다. 범용 경로 비용은 5/2이고 저부하에서 고부하로 전환하면 어떤 경로든 3을 더 씁니다. 기실행이면 확인하고 아니면 한 번만 실행합니다. 두 경우에 같은 경로 비용을 부과합니다. 모든 경로가 유한 시간 안에 성공하며 처리 중 다른 주체가 같은 요청을 실행하지 않는다는 가정입니다. 직렬 요청의 누적 효과가 매번 정확히 1이고 비용이 1~8이라는 점을 Lean에서 확인했습니다. 실제 OS 성공, 원자성, 재시작 동작은 검증하지 않았습니다.

초기 카운터는 7입니다. 새 신호가 1이면 1 증가시키고 0이면 3 감소시키며 0~7로 제한합니다. 갱신 후 카운터가 0이면 낮은 부하용, 1이면 범용, 2 이상이면 높은 부하용 경로를 선택합니다. 나머지 한 비트에 $d$를 덮어씁니다. 16개 코드 모두에 도달하는 입력열을 `T4.Filter.rates`에서 구성했습니다.

| 항목 | 값 |
|---|---|
| 메모리, 관측, 행동 | 16, 4, 6 |
| 고정 초기점의 전체 결정론적 표 수 | $16^{64}6^{16}$ |
| 닫힌계 상태와 검사한 전이 | 32개, 256개 |
| 명목 장기 평균 | 3812614826513/1860294661440 |
| 최악 장기 평균 | 21/4 |
| 80% 명목과 20% 경로 전체 교체 | 6254251569653/2325368326800 ≈ 2.689574592 |
| 정수 배율 | 7441178645760 |

초기점에서 000, 001을 입력하면 부하가 높고 카운터가 1입니다. 이어 001, 011을 반복하면 비용 5와 11/2가 교대로 듭니다. 이 실제 사이클의 평균이 최악 상한과 같습니다.

### 4. 재현 및 잘못된 증명서 거절

`python3 t4build.py`는 Python 표준 라이브러리로 후보를 다시 생성하면서 저장한 세 파일과 바이트 단위로 비교합니다. 후보 270개는 포화 카운터 5종과 시프트 레지스터 1종에 두 임계값 조합 45개를 적용했습니다. 유리수 선형계와 최대 평균 사이클 계산으로 80 대 20 혼합 비용을 최소화하는 후보를 골랐습니다. 혼합 비용과 순위는 스크립트 계산이며 Lean은 선택한 정책의 두 개별 비용을 검증합니다. 전체 후보 표는 track4.csv, 정책과 잠재함수는 t4candidate.json에 있습니다.

`t4render.py`는 정수 데이터를 고정된 Lean 표로 옮깁니다. 단일 증명서 검사는 `t4build.py`를 가져오지 않습니다.

생성기는 다음 요청의 비용과 갱신에서 이전 $d$가 쓰이지 않는 점을 이용해 16상태로 계산합니다. Lean은 양쪽 $d$를 포함한 32상태 전체에서 다시 확인합니다. 환경 명세 T4System.lean, 검증기 T4Core.lean과 T4Bounds.lean, 결과 T4Result.lean은 생성기가 쓰지 않습니다. 생성된 T4Candidate.lean의 데이터는 `rfl`로 검사합니다. 커널은 Python의 계산 정확성을 가정하지 않습니다. 생성기 자체나 명세 파일을 교체할 수 있는 공격자에 대한 보호는 별도 문제입니다.

깨끗한 임시 사본에서 아래 치환을 한 번에 하나씩 적용하고 T4Candidate와 T4Result를 순서대로 다시 빌드합니다. 세 경우 모두 원본 후보는 컴파일되고 `T4.Filter.passed`에서 거절되어야 합니다.

| 결함 | 원문 | 치환 |
|---|---|---|
| 명목 잠재함수 1단위 오차 | `19086733664915` | `19086733664916` |
| 닫히지 않는 사이클 | `cycle := [(false,false,true), (false,true,true)]` | `cycle := [(false,false,true)]` |
| 기실행 여부 반전 | `(m.1,read m.2)` | `(!m.1,read m.2)` |

## 6. NL2Contract v0.1 실현 가능성

### 세 가지 접합 결정

1. **무한 실행은 `Nat → Step`으로 정의합니다.** `past u n`은 최초 n개 스텝의 시간순 목록입니다. C(n)은 그 목록의 누적 생성 횟수입니다. `Live u`는 어떤 유한한 n에서 C(n) = 1임을 요구합니다. 유효한 요청 한 건에 대해 환경 가정을 만족하고 통지에 모순이 없는 모든 실행에 이 조건을 부과합니다. 특정 기한이나 유한 탐색 상한은 없습니다. 공정성은 외부 가정으로 분리합니다.
2. **성공 통지는 생략할 수 있습니다.** S1은 성공 시점을 확인해 사용자에게 보고할 의무를 명시하지 않습니다. 아래 비원자적 모델에서는 재시도 허가의 진실성, 원 요청의 늦은 도착 배제, 재발행의 성공이 보장되면 미실행인 경우에만 통지를 요구해도 충분합니다. 네 가지 약한 가정의 부분집합 16개를 비교하면 네 조건 모두 포함한 조합만 실현 가능합니다. 이 최소성은 아래 관측·행동·효과 귀속과 가정 분해에서 성립합니다.
3. **EA5에서는 수락된 명령에 한해 `min 1 (C + 1)`을 도출합니다.** 실제 효과가 생기는 조건은 원 요청과 모든 재시도가 같은 키의 중복 제거 연산을 통과하고, 이 스텝에 수락되며, 그 전 횟수가 0인 경우입니다. 이미 2회 생성된 세계를 1로 고치지 않습니다. 모든 명령이 영원히 유실되는 실행도 중복 제거 조건을 만족하므로 실제 수락 조건이 추가로 필요합니다.

### 시험 범위와 출처

원문은 “같은 요청을 재개해도 프로세스 생성은 중복되지 않아야 하며, 유효한 요청은 결국 실행되어야 한다.”입니다. 시간 0의 `arrived`와 최초 `issueSpawn`은 주어진 복구 시험의 고정 전사입니다. 정책은 이후 각 스텝의 현재 관측까지 포함한 시간순 `List Obs`만 읽습니다. 요청 키와 최초 요청의 한 세대가 대상입니다. 외부 실행 횟수와 전송 중 요청 수는 정책에 주어지지 않습니다. 관측 목록에 접근할 수 있다는 모델 가정은 구현이 재시작 후 이력을 복원한다는 보장을 주지 않습니다. 이력의 영구 저장, 원자성, 전송 기한을 원문에서 도출하지 않았습니다.

- **U1은 미정입니다.** 실현 가능성 정리는 누적 횟수 기준입니다. 동시 생존 검사도 별도로 보존했고 생성·종료·재생성은 후자에서만 통과합니다. 동일 스텝에서는 생성 후 종료 순서입니다. 검사기는 존재하지 않는 대상의 종료를 따로 거절하지 않습니다.
- **U2도 미정입니다.** 유효 요청의 진행을 증명했습니다. 무효 요청 실행 금지를 함께 채택하면 유효 여부만 다른 두 경우에 외부 효과까지 같은 실행을 허용할 수 없습니다. `hidden_validity`가 증명하는 충돌에는 실제 실행 전체의 동일성이 필요합니다. 관측만 같아도 충돌한다는 결론은 여기서 나오지 않습니다. 유효성 판정 시점과 무효 시 최초 명령 차단 경로는 별도 계약이 필요합니다.
- `NoDeadEnd`는 아직 생성이 없고 현재 스텝에서도 생성이 없을 때 의무를 포기하면 모든 연장에서 실패합니다. 같은 스텝에서 생성과 포기가 함께 있으면 제공된 코드대로 생성이 우선합니다. `silence_not_progress`는 이 검사의 모든 접두사 통과와 진행 실패가 양립함을 보입니다.
- **스텝 직전 기준은 별도 선택지입니다.** `StrictNoDeadEndBool`은 유효 요청의 첫 생성과 포기가 겹쳐도 거부합니다. `strict_equiv`가 임의의 접두사에서 직전 누적 횟수를 확인하는 명세와의 동치를, `strict_dead_end`가 그 시점 포기의 모든 연장에 대한 실패를 증명합니다. `strict_refines`와 `simultaneous_separation`은 이 조건이 기존 검사보다 엄격함을 보입니다. 기존 `Guarded`와 16개 조합의 판정에는 적용하지 않았습니다.
- 모순 이후 추가 명령 금지는 제어기 측 의무입니다. 제공된 `trContradictionPrefix`는 모순 스텝에서 기다리므로 원래 `Tier2ContradictionSafeBool`을 통과하지만 새 `Tier2HaltBool`은 거부합니다. 두 정책은 모순이 관측된 바로 그 시점부터 계속 격리합니다. 이전 외부 효과를 소급 취소하지 않으며 일방적인 거짓 응답까지 모순 검출로 잡을 수 있다는 보장도 없습니다.

### 비원자적 복구 모델

`Cause`는 관측되지 않는 실제 효과를 최초 요청 또는 어느 한 후속 명령에 귀속합니다. 각 발행은 개별적으로 효과가 최대 1회이며, 후속 효과는 해당 발행보다 이를 수 없습니다. 한 스텝에 효과는 최대 1개입니다. 발행과 효과가 같은 스텝일 수 있습니다. 명령 간 중복 제거는 가정하지 않습니다. 임의 지연 및 영구 소실을 허용합니다. `Cause`와 아래의 `Shared`는 `inFlightAfter`와 `worldExitedNow`의 물리적 일관성을 제약하지 않습니다. 두 필드는 정책의 입력에서도 제외됩니다.

`Permit`은 이전에 확정 실행도 확정 미실행도 보지 못한 상태에서 처음 확정 미실행을 받는 스텝입니다. 정책은 그때에만 한 번 재발행합니다. 최초 요청만 통지 대상입니다. 재시도 성공을 같은 세대의 `ackExec`로 기록해 모순을 만드는 해석은 사용하지 않았습니다.

| 스위치 | 검사한 약한 조건 | 제거 시 반례 |
|---|---|---|
| EA1 | 허용 시점 이전에는 원 요청의 효과가 없다 | 기실행 후 거짓 미실행 통지가 와서 재발행이 중복된다 |
| EA2 | 원 요청 효과가 존재하거나 언젠가 허용 신호가 온다 | 시험 1에서 미실행 영구 침묵과 기실행 통지 지연을 구별하지 못한다 |
| EA3 | 허용 스텝 및 그 이후에는 원 요청이 효과를 내지 않는다 | 허용 직전 0회가 참이어도 재시도 뒤 원 요청이 도착한다 |
| EA4 | 원 요청 효과가 존재하거나 발행한 재시도마다 언젠가 효과가 발생한다 | 확정 미실행 후 모든 재발행이 영원히 유실된다 |

동치 정리 `realizable_iff`와 `executable_iff`가 nlc.csv의 전 행을 포괄합니다. `Solves`는 정책을 따르는 모든 실행의 모든 접두사에 기존 `NoDeadEnd`와 모순 즉시 격리를 요구합니다. 안전성과 진행성은 허용된 실행 중 통지가 모순되지 않는 모든 실행에 요구합니다. `all_nonempty`는 각 정책과 가정 조합마다 그런 실행이 적어도 하나 존재함을 보입니다. 개별 분기의 도달성은 별도 확인이 필요합니다. `tier1`은 EA2·EA4 없이도 누적 안전성을 보존합니다. `exact_progress`는 위 정책에서 안전을 전제할 때 약한 두 진행 조건의 결합과 실제 진행이 동치임을 증명합니다. `weaker_witness`는 성공 통지가 없고 임의로 늦게 원 요청이 실행되더라도 재시도를 허가하지 않으면 두 의무를 달성할 수 있음을 보입니다.

시험 2의 **신뢰할 수 있는 양쪽 통지**는 별도 계약 `Definitive`로 둡니다. 언젠가 한쪽 결과가 오며 모든 `ackExec`에는 그보다 앞선 원 요청의 실행이 있어야 합니다. 모든 `ackCleanFail`은 과거와 미래 전체에서 원 요청의 실행을 배제합니다. `BothNotices` 자체는 순서와 개별 통지의 진실성을 요구하지 않는 중간 조건입니다. `definitive_notices`와 `both_suffice`로 `Complete`를 얻고, `two_sided_policy`는 별도 가정 `Delivered` 아래에서 안전성·진행성·격리를 증명합니다. `definitive_examples`는 두 결과의 실행을 구성합니다. 미실행 쪽에서는 스텝 1에 통지·재발행·재발행 효과가 모두 발생합니다.

EA1을 종국 미실행의 진실성으로 정의하면 EA3가 그 안에 들어갑니다. 따라서 네 가정의 독립성은 정의에 따라 달라집니다. `test3_impossible`은 통지 없이 현재 0회인 두 실행을 비교합니다. `needs_fence`는 허용 직전까지 실행되지 않았다는 통지가 참이어도 이후 도착을 배제해야 한다는 점을 보입니다. 이 반례의 `confirmed`는 미실행 통지를 반복합니다. EA1은 첫 허용 시점 이전의 원 요청 효과만 검사하므로 이후 통지의 진실성은 제약하지 않습니다.

### 반례와 수락 모델

- `test1_impossible`과 `test3_impossible`은 임의의 정책을 양화합니다. 유실 세계의 진행에서 실제 재발행 시점 k를 얻어 시험 1은 성공 통지를 k 뒤까지 지연하고 시험 3은 원 요청을 재발행 효과 바로 뒤에 도착시킵니다. 두 세계의 관측 접두사가 일치하므로 결정론적 정책은 그 시점에 같은 행동을 취합니다. 하나의 유한 쌍만으로 무한 대기 불가능성을 주장하지 않습니다.
- EA5의 `Shared`는 각 수락을 해당 스텝 또는 그 이전의 서로 다른 발행에 대응시킵니다. `shared_live_iff`는 적어도 한 번의 수락과 진행이 동치임을 증명합니다. `test4_orders`와 `test4_both`는 최초 발행과 첫 재시도가 스텝 1과 2에 실제 수락되는 두 순서와 누적 생성 1회를 보입니다. `same_step_accept`에서는 스텝 1에 재발행·수락·첫 생성이 겹칩니다. `atomic_alone_impossible`은 EA5 단독의 영구 유실 반례입니다.
- `atomic_policy`는 모순이 없으면 매번 재발행하는 존재 증명용 정책입니다. `Fair`는 스텝 1부터 매 스텝 빠짐없이 재발행한 경우에만 실행 전체에서 적어도 한 번의 수락을 요구합니다. `TailFair`는 임의의 유한한 지연 후 매 스텝 재발행하는 경우에도 이를 요구합니다. `tail_suffices`와 `fair_separation`은 두 조건을 구분합니다. 첫 재발행을 한 번 거른 뒤 영원히 재발행해도 모두 유실되는 실행은 `Fair`를 만족하고 `TailFair`를 위반합니다. 두 조건 모두 매 명령의 수락이나 무한히 많은 수락을 요구하지 않습니다. 이 정책은 완료 보고나 발행 중단까지 보장하지 않습니다. 실제 OS에서의 원자성 구현, 중복 제거 키 수명, 비용·쿼터, 원장의 복원성은 미증명입니다.

NLCKernel, NLCStream, NLCPolicy, NLCProfiles, NLCWorlds, NLCRealizability, NLCAtomic, NLCHandoff, NLCPrecision 순으로 컴파일합니다. 두 Lean 버전에서 공개 정리 80개 모두 공리 의존성이 없습니다. 모순 시 행동을 `haltContradiction`에서 `waitPending`으로 바꾼 격리 사본은 두 버전에서 거부됐습니다.

## 7. 로컬에서 재현하기

압축을 풀고 `RollingMemory_v2` 폴더 안에서 실행합니다. Python 3.9 이상과 이미 설치된 두 Lean 배포판만 사용합니다. 사용자 지정 경로는 README.md에서 확인할 수 있습니다.

```sh
python3 -B verify.py --both --logs local-logs
python3 -B verify.py --both --track4-only
```

첫 명령은 전체 빌드, 공리 검사, 수치 대조, 후보 탐색 재현, 오류 주입을 수행합니다. 둘째 명령은 고정된 4비트 제어기와 증명서만 검사합니다. 탐색기 파일을 제외한 사본에서도 둘째 명령을 별도로 실행했습니다. 일반 검사와 독립 검사의 전체 기록은 `validation`과 `validation/fixed`에 각각 있습니다.

- `modules.py`가 빌드 순서를 정의합니다. `verify.py`는 공개 정리 목록을 원본 선언 및 두 목록 파일과 대조하고 `-DwarningAsError=true`로 빌드합니다. 임시 폴더에서 각 이름에 대해 `#print axioms`를 실행해 정확히 무의존 보고만 허용합니다.
- `t1check.py`, `t2check.py`, `t3measure.py`는 수치표와 예제를 독립 대조합니다. `t4build.py`는 유리수 선형계와 최대 평균 사이클로 후보를 계산합니다. `t4verify.py`는 선택된 JSON, 환경 파일, 생성된 Lean 표, 비용과 사이클을 대조합니다.
- `RollingMemory_v2_results.csv`는 요약입니다. 각 트랙 CSV 원본, `nlc.csv`, `negative_results.csv`, `theorem_index.csv`를 동봉했습니다. `t4candidate.json`의 질량 분모는 80입니다. 비용·H·J·평균은 scale로 나눕니다. H와 J 배열의 인덱스는 부하 비트의 8배에 카운터를 더한 값입니다. 각 배열을 두 기실행 여부에 공통 적용합니다.

### 오류 주입

정상 빌드 뒤 사본에 결함 하나만 주입했습니다. 파일 누락, 파싱 실패, 시간 초과, 자원 부족은 의도한 거부로 세지 않습니다. Track 4는 변형된 후보를 먼저 컴파일하고 원래 결과 정리를 다시 검사합니다.

| 시험 | 변조 | 실패한 정리 | 4.16.0 | 4.33.1 |
|---|---|---|---|---|
| T1-memory | 직전 신호를 항상 0으로 기록 | `remember_route` | 거부 | 거부 |
| T1-mean | 동전 정책의 명목 분자를 23에서 22로 축소 | `improves_both` | 거부 | 거부 |
| T2-update | 강건 갱신을 상수 0으로 변경 | `robust_cert` | 거부 | 거부 |
| T3-hits | 보존 적중 질량을 8에서 9로 변경 | `parity_point` | 거부 | 거부 |
| T4-bias | 명목 잠재함수 한 칸에 1을 더함 | `passed` | 거부 | 거부 |
| T4-cycle | 사이클에서 두 번째 외란 삭제 | `passed` | 거부 | 거부 |
| T4-act | 기실행 여부 출력 반전 | `passed` | 거부 | 거부 |
| NLC-halt | 즉시 격리를 대기로 변경 | `append_aligned` | 거부 | 거부 |

### 증명과 외부 가정의 경계

| 영역 | 커널에서 확인한 내용 | 별도 확인이 필요한 내용 |
|---|---|---|
| 명목 하한 | 유한 지지집합, 매 스텝 독립 추출, 기댓값의 법칙을 만족하는 모든 표 분포에 대한 정리와 구체적인 이진 유리수 사례 | 외부 난수원의 독립성, 실수 확률 라이브러리와의 대응 |
| 최악 비용 | 결정론적 정책군의 정확한 경계와 확률 정책의 엄격한 개선, 특정 두 확률 정책의 정확한 비용 | 확률 정책 전체에서 각 $w$의 전역 최적값, 표본별 최악 계약의 최적값 |
| 압축과 판독 | 명시한 수동 환경 모형에서의 최소성, 사영을 이용한 공유, 고정 분포에서 적중률과 정보비의 대수적 관계 | 행동에 의한 환경 변경, 로그의 수치 정확성, 모든 분포에서 같은 갱신이 최적인지 여부 |
| 4비트 | 고정한 환경과 선택한 제어기에서 모든 접두사의 안전성, 장기 기대 평균과 경로 최댓값의 일치 경계 | 탐색 후보 순위의 전역 최적성, 부하 분포의 실측 적합성, 표본별 수렴 |
| 요청 재개 | 주어진 최초 발행과 관측 이력에서의 실현 가능성, 가정 제거 반례, 모순 이후 격리 | 원문의 U1·U2 선택, 재시작 뒤 이력 보존, 실제 전송·수락·중복 제거·프로세스 종료의 OS 의미론 |

이 코드는 독립적인 순수 Lean 모델입니다. Rust 데몬, CLI, Chisel, SystemVerilog의 실행과 모델 전이 사이의 대응이나 운영 훅 적용은 검증하지 않았습니다. 현재 검사기는 고정된 명세와 검증기 자체를 신뢰합니다. 에이전트가 명세·감사 목록·검증기를 함께 바꿀 수 있는 작업 환경에서는 이 파일들의 변경 승인 경로를 별도로 관리해야 합니다.

## 8. 공개 정리 목록

아래는 모듈별 전체 목록입니다. `theorem_index.csv`에는 각 이름이 한 행에 있고 `theorems.txt`에는 정규 이름만 있습니다.

### 기존 RollingMemory · 179개

| 모듈 | 개수 | 정규 이름 |
|---|---:|---|
| SafeProgress | 16 | `SafeProgress.Game.dead_action`, `SafeProgress.Game.move_exists`, `SafeProgress.Game.rank_bound`, `SafeProgress.Game.run_exists`, `SafeProgress.Game.safe_progress`, `SafeProgress.Game.eventual_progress`, `SafeProgress.Stop.idle_forever`, `SafeProgress.Stop.poll_decreases`, `SafeProgress.Stop.reject_false_ok`, `SafeProgress.Stop.exact_budget`, `SafeProgress.Stop.idle_allowed`, `SafeProgress.Stop.budget_for_each_delay`, `SafeProgress.Stop.no_uniform_budget`, `SafeProgress.ChoiceExample.first_wins`, `SafeProgress.ChoiceExample.second_wins`, `SafeProgress.ChoiceExample.union_can_avoid_goal` |
| PartialObservation | 22 | `PartialObservation.Plant.retains_actual`, `PartialObservation.Plant.forces_iff`, `PartialObservation.Plant.advance`, `PartialObservation.Plant.tracks`, `PartialObservation.Plant.actual_progress`, `PartialObservation.Recovery.incompatible`, `PartialObservation.Recovery.separation_necessary`, `PartialObservation.Recovery.common_stream_impossible`, `PartialObservation.Recovery.decision_sound`, `PartialObservation.Recovery.decision_live`, `PartialObservation.Recovery.recovery_iff`, `PartialObservation.Recovery.history_congr`, `PartialObservation.Recovery.OneSided.pairwise_distinct`, `PartialObservation.Recovery.OneSided.silent_prefix`, `PartialObservation.Recovery.OneSided.impossible`, `PartialObservation.Recovery.TwoSided.fits_history`, `PartialObservation.Recovery.TwoSided.extend`, `PartialObservation.Recovery.TwoSided.separates`, `PartialObservation.Recovery.TwoSided.delayed_witness`, `PartialObservation.Recovery.TwoSided.verified`, `PartialObservation.LateEffect.snapshot_insufficient`, `PartialObservation.LateEffect.shared_key_suffices` |
| Frontier | 2 | `Frontier.mem_minima`, `Frontier.mem_minima_exhaustive` |
| Information | 4 | `Information.Problem.policy_iff`, `Information.Problem.conflict`, `Information.Problem.transfer`, `Information.Problem.feasible_iff` |
| RecoveryTradeoffs | 12 | `Tradeoffs.necessary`, `Tradeoffs.read_correct`, `Tradeoffs.policy_works`, `Tradeoffs.characterization`, `Tradeoffs.one_bit_enough`, `Tradeoffs.feasible_exact`, `Tradeoffs.monotone`, `Tradeoffs.exhaustive`, `Tradeoffs.minima_spec`, `Tradeoffs.minimal_iff`, `Tradeoffs.counts_exact`, `Tradeoffs.frontier_exact` |
| Synthesis | 4 | `Tradeoffs.Search.same`, `Tradeoffs.Search.exact_search`, `Tradeoffs.Search.correct_minima`, `Tradeoffs.Search.computed_exact` |
| BaseMemory | 11 | `BaseMemory.zero_code`, `BaseMemory.zero_iff`, `BaseMemory.simulate`, `BaseMemory.positive_iff`, `BaseMemory.saturation`, `BaseMemory.equivalent`, `BaseMemory.exact_bits`, `BaseMemory.minimum_spec`, `BaseMemory.covers`, `BaseMemory.distinct`, `BaseMemory.tally` |
| CodeCapacity | 2 | `CodeCapacity.has_iff`, `CodeCapacity.capacity` |
| RetryModel | 3 | `Retry.active_iff`, `Retry.best_attained`, `Retry.best_lower` |
| RetryCapacity | 6 | `Retry.covers`, `Retry.certify`, `Retry.slot_bound`, `Retry.table_bound`, `Retry.offered_code`, `Retry.realizable` |
| RobustCost | 5 | `Retry.peak_upper`, `Retry.peak_attained`, `Retry.mixed_upper`, `Retry.mixed_attained`, `Retry.worst_mean500` |
| FrontierBits | 6 | `Retry.risk_exact`, `Retry.mean_mono`, `Retry.risk_mono`, `Retry.winners_fit`, `Retry.zero_impossible`, `Retry.menu_optima` |
| Machines | 7 | `Retry.exact_effect`, `Retry.project`, `Retry.implement`, `Retry.minimum_bits`, `Retry.optimal`, `Retry.saturation`, `Retry.switch_at_three` |
| RobustEnvelope | 5 | `Retry.score_exact`, `Retry.envelope`, `Retry.optimal_mixture`, `Retry.threshold_one`, `Retry.threshold_three` |
| HistoryCompression | 10 | `HistoryCompression.realizes`, `HistoryCompression.compatible_of_works`, `HistoryCompression.controller_iff`, `HistoryCompression.same_future`, `HistoryCompression.compatible_iff`, `HistoryCompression.common_future_action`, `HistoryCompression.Delay.separate`, `HistoryCompression.Delay.current_action_fails`, `HistoryCompression.Delay.four_states_needed`, `HistoryCompression.Delay.four_states_work` |
| FreshHints | 6 | `FreshHints.exact_each`, `FreshHints.prefix_cost`, `FreshHints.prefix_bounds`, `FreshHints.prefix_envelope`, `FreshHints.repeat_iff`, `FreshHints.optimal_repeat` |
| Slice | 3 | `Delay.no_zero`, `Delay.slice_one`, `Delay.slice_two` |
| Amortize | 4 | `Delay.lower_bound`, `Delay.upper_bound`, `Delay.path_le_peak`, `Delay.peak_attained` |
| Certificates | 1 | `Delay.certified` |
| Requests | 15 | `Delay.exact_iff`, `Delay.valid_correct`, `Delay.cost_range`, `Delay.safety_progress`, `Delay.compulsory`, `Delay.normalize_valid`, `Delay.normalize_step`, `Delay.normalize_run`, `Delay.normalized_cost`, `Delay.normalize_budget`, `Delay.shift_exact`, `Delay.one_fits`, `Delay.two_fits`, `Delay.three_fit`, `Delay.min_bits` |
| Winners | 5 | `Delay.single_budget`, `Delay.fast_budget`, `Delay.hedge_budget`, `Delay.shift_budget`, `Delay.winners` |
| LowerRates | 5 | `Delay.fixed_length`, `Delay.simulated_floor`, `Delay.absolute_floor`, `Delay.binary_floor`, `Delay.single_floor` |
| MemoryRule | 4 | `Delay.keep_parity`, `Delay.raw_floor`, `Delay.zeros_worst`, `Delay.ones_worst` |
| BlendMath | 2 | `Delay.blend_lo`, `Delay.blend_hi` |
| RateMath | 3 | `Delay.rate_bound`, `Delay.threshold`, `Delay.tradeoff` |
| JointFrontier | 9 | `Delay.actual_floor`, `Delay.necessary`, `Delay.two_pareto`, `Delay.one_optimal`, `Delay.saturated`, `Delay.mixture_lower`, `Delay.mixture_upper`, `Delay.optimal_mixture`, `Delay.edges_mixture` |
| StreamResults | 4 | `Delay.ongoing`, `Delay.raw_limit`, `Delay.capped_optimum`, `Delay.twenty` |
| Interpretation | 3 | `Delay.stationary`, `Delay.posterior`, `Delay.stationary_cost` |

### T1 · 74개

| 모듈 | 개수 | 정규 이름 |
|---|---:|---|
| T1Mealy | 14 | `Mealy.exact_effect`, `Mealy.same_cost`, `Mealy.preserve_moore`, `Mealy.fallback_budget`, `Mealy.remember_route`, `Mealy.every_request_cost_one`, `Mealy.remember_budget`, `Mealy.achieve`, `Mealy.zero_floor`, `Mealy.all_floors`, `Mealy.lower_cost`, `Mealy.mixed_lower`, `Mealy.mixed_achieve`, `Mealy.timing_boundary` |
| T1Line | 8 | `T1Line.midpoint`, `T1Line.linear_midpoint`, `T1Line.never_unique`, `T1Line.strict_outside`, `T1Line.quarter`, `T1Line.capped_pair`, `T1Line.hedge_attains`, `T1Line.nonlinear_optimum` |
| T1Local | 2 | `RandomMoore.trials_lower`, `RandomMoore.sym_lower` |
| T1Mean | 2 | `RandomMoore.Law.cubeAdd`, `RandomMoore.Law.symmetrize` |
| T1Stochastic | 11 | `RandomMoore.natCopies`, `RandomMoore.meanCopies`, `RandomMoore.Predictor.bias_low`, `RandomMoore.Predictor.bias_bound`, `RandomMoore.Predictor.scale_add`, `RandomMoore.Predictor.scale_mono`, `RandomMoore.Predictor.move_add`, `RandomMoore.Predictor.move_mono`, `RandomMoore.Predictor.move_const`, `RandomMoore.Predictor.exchange`, `RandomMoore.Predictor.local_bound` |
| T1Horizon | 2 | `RandomMoore.Predictor.full_shift`, `RandomMoore.Predictor.amortized` |
| T1Weight | 1 | `T1Line.all_weights` |
| T1Limit | 1 | `RandomMoore.Predictor.nominal_floor` |
| T1Slice | 4 | `RandomMoore.slice_two`, `RandomMoore.normalize_valid`, `RandomMoore.normalize_walk`, `RandomMoore.normalize_observation` |
| T1Controller | 2 | `RandomMoore.supported`, `RandomMoore.stochastic_floor` |
| T1Rate | 1 | `RandomMoore.stochastic_rate` |
| T1DScalar | 2 | `RandomMoore.Dyadic.reflect`, `RandomMoore.Dyadic.cancel_right` |
| T1Dyadic | 6 | `RandomMoore.Dyadic.fair_positive`, `RandomMoore.Dyadic.half_mass`, `RandomMoore.Dyadic.demo_random`, `RandomMoore.Dyadic.demo_floor`, `RandomMoore.Dyadic.demo_rate`, `RandomMoore.Dyadic.demo_cap` |
| T1Attain | 2 | `RandomMoore.fast_bill`, `RandomMoore.optimal_bill` |
| T1Coins | 7 | `Coins.safe_every_coin`, `Coins.private_expectation`, `Coins.improves_both`, `Coins.improves_at_four`, `Coins.strict_gains`, `Coins.deterministic_impossible`, `Coins.pathwise_counter` |
| T1Interval | 5 | `Coins.endpoints`, `Coins.interpolate`, `Coins.interior_low`, `Coins.interior_high`, `Coins.open_interval` |
| T1Mix | 4 | `Coins.sampled_safe`, `Coins.sampled_expectation`, `Coins.sampled_mix`, `Coins.open_interval_realized` |

### T2 · 25개

| 모듈 | 개수 | 정규 이름 |
|---|---:|---|
| T2Rates | 14 | `T2.certified`, `T2.nominal_lower`, `T2.worst_lower`, `T2.nominal_min`, `T2.worst_min`, `T2.one_adversary`, `T2.average_cert`, `T2.robust_cert`, `T2.attained`, `T2.avg_gap`, `T2.robust_gap`, `T2.no_shared_update`, `T2.fixed_output`, `T2.symmetric_min` |
| T2Minimal | 5 | `T2.singleton_memory`, `T2.singleton_action`, `T2.singleton_environment`, `T2.singleton_observation`, `T2.binary_failure` |
| T2Share | 6 | `T2.projected_cost`, `T2.common_projection`, `T2.product_caps`, `T2.binary_product`, `T2.binary_three_codes`, `T2.binary_two_impossible` |

### T3 · 15개

| 모듈 | 개수 | 정규 이름 |
|---|---:|---|
| T3Trade | 6 | `T3.hit_cover`, `T3.cover_bound`, `T3.write_preserve`, `T3.perfect_requires`, `T3.hard_separation`, `T3.retain_blocks_write` |
| T3Info | 3 | `T3.joint_history`, `T3.information_terms`, `T3.bounded_hits` |
| T3Example | 6 | `T3.stationary`, `T3.half_trade`, `T3.parity_point`, `T3.overwrite_point`, `T3.correlated`, `T3.mandatory_bit` |

### T4 · 13개

| 모듈 | 개수 | 정규 이름 |
|---|---:|---|
| T4Core | 2 | `T4.sound`, `T4.safety` |
| T4Bounds | 4 | `T4.average`, `T4.worst_upper`, `T4.worst_lower`, `T4.long_run` |
| T4API | 1 | `T4.certify` |
| T4System | 1 | `T4.Filter.covers` |
| T4Result | 4 | `T4.Filter.passed`, `T4.Filter.checked`, `T4.Filter.exact_effect`, `T4.Filter.rates` |
| T4Report | 1 | `T4.Filter.report` |

### 명세 접합 · 80개

| 모듈 | 개수 | 정규 이름 |
|---|---:|---|
| NLCKernel | 7 | `safeCumulative_equiv`, `safeConcurrent_equiv`, `invalidNeverExecuted_equiv`, `noDeadEnd_equiv`, `obsConsistent_equiv`, `tier2_equiv`, `halt_equiv` |
| NLCStream | 11 | `NLC.history_succ`, `NLC.count_step`, `NLC.count_mono`, `NLC.effect_grows`, `NLC.seen_effect`, `NLC.live_effect`, `NLC.effect_live`, `NLC.duplicate`, `NLC.safe_iff`, `NLC.hidden_validity`, `NLC.checked_guards` |
| NLCPolicy | 5 | `NLC.flags_step`, `NLC.reflected`, `NLC.permit_unique`, `NLC.retry_iff`, `NLC.quarantine` |
| NLCProfiles | 5 | `NLC.both_suffice`, `NLC.tier1`, `NLC.tier1_progress`, `NLC.exact_progress`, `NLC.sufficient` |
| NLCWorlds | 16 | `NLC.projected`, `NLC.executed_by`, `NLC.emitted_world`, `NLC.available_retry`, `NLC.clean_pulse`, `NLC.consistent_if_no_exec`, `NLC.consistent_if_no_fail`, `NLC.notice_arrives`, `NLC.alias_prefix`, `NLC.late_alias`, `NLC.flight_alias`, `NLC.retry_needed`, `NLC.prior_collision`, `NLC.late_collision`, `NLC.test1_impossible`, `NLC.test3_impossible` |
| NLCRealizability | 11 | `NLC.clean_legal`, `NLC.legal_old`, `NLC.all_nonempty`, `NLC.delayed_suffices`, `NLC.needs_truth`, `NLC.needs_notice`, `NLC.needs_fence`, `NLC.no_delivery`, `NLC.needs_delivery`, `NLC.realizable_iff`, `NLC.weaker_witness` |
| NLCAtomic | 9 | `NLC.no_rollback`, `NLC.shared_step`, `NLC.shared_safe`, `NLC.accepted_step`, `NLC.shared_live_iff`, `NLC.persist`, `NLC.atomic_policy`, `NLC.atomic_alone_impossible`, `NLC.test4_orders` |
| NLCHandoff | 5 | `NLC.finite_dead_end`, `NLC.silence_not_progress`, `NLC.handoff_separations`, `NLC.initial_zero`, `NLC.executable_iff` |
| NLCPrecision | 11 | `NLC.definitive_notices`, `NLC.two_sided_policy`, `NLC.definitive_examples`, `NLC.tail_suffices`, `NLC.fair_separation`, `NLC.test4_both`, `NLC.same_step_accept`, `NLC.strict_equiv`, `NLC.strict_refines`, `NLC.strict_dead_end`, `NLC.simultaneous_separation` |
