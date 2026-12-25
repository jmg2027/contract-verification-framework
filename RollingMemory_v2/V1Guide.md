# Lean 4 · 반복 제어기와 기억 예산

먼저 RollingMemory.md를 읽으면 된다. stream_frontier.csv에는 정확한 분수로 기록한 정책별 비용이 있다. MemoryBits.md와 bit_frontier.csv는 이전 8종 힌트 실험이다.

## 로컬 검증

압축 해제한 디렉터리에서 Lean 4와 Python 3.9 이상으로 실행한다. Lean Std와 Python 표준 라이브러리만 필요하다. 첫 명령은 전체 증명, 둘째 명령은 격리된 복사본에서 의도적으로 만든 오류를 검출하는지 점검한다.

```sh
python3 verify.py
python3 negative.py
```

Lean이 PATH에 없으면 두 스크립트 모두 첫 인자로 실행 파일의 절대 경로를 받는다.

```sh
python3 verify.py "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
```

macOS arm64의 Lean 4.16.0과 4.33.1로 검사했다. 기존 공개 정리 105개에 74개를 추가했다. 검사기는 새 임시 디렉터리에서 경고를 오류로 처리하고, theorems.txt의 179개 정리를 #print axioms로 검사한다. 이 검사는 명세 자체의 타당성이나 검사기의 변조 방지를 보장하지 않는다.

## 증명 지도

| 파일 | 주요 결과 |
|---|---|
| HistoryCompression.lean | 이력 압축에서 공통 행동과 후속 코드의 일관성, 직전 비트의 정확한 지연 출력에 필요한 4개 상태 |
| FreshHints.lean | 앞선 8종 힌트 실험을 그대로 반복할 때의 이력별 하한과 달성 |
| StreamCore.lean, Requests.lean | 기계, 정확히 한 번의 효과, 비용, 도달하지 않는 코드의 정규화, 1비트 최소성 |
| Slice.lean | 2비트 임의 기계에서 한 가지 기실행 여부를 고정하면 이진 기계로 모사 가능 |
| Amortize.lean | 잠재함수로 모든 길이에 명목·최악 상하한 전파, 최악 비용을 내는 입력열의 존재 |
| PotentialData.lean, Certificates.lean | 144개 표와 잠재함수 후보를 모든 상태에서 검증 |
| Winners.lean, LowerRates.lean | 상한을 달성하는 제어기와 임의 구현에 대한 하한 |
| MemoryRule.lean, Interpretation.lean | 홀짝 갱신의 의미, 최신 입력 덮어쓰기의 한계, 최악 반복열, 정상분포의 조건부 비율 |
| RateMath.lean, BlendMath.lean, JointFrontier.lean | 유리 상한과 임의 혼합비, two_pareto, optimal_mixture |
| StreamResults.lean | 무한 입력의 각 요청에 대한 ongoing, 최악 평균 제약 capped_optimum, 20% 혼합 최적성 twenty |

명목 분포는 고정된 기실행 여부 열에서 신호가 공정한 독립 비트인 경우다. 시간순 요청 목록의 과거는 최신 사건이 앞에 있고 비용 트리의 미래 입력 목록은 가장 이른 사건이 앞에 있다. Budget m r g w에서 실제 요청당 상한은 각각 g/(3r), w/(3r)이다. Mixed m x y r a는 a/(3r(x+y))를 의미하며 r과 x+y는 양수로 설정한다. Alpha는 y/(x+y)다.

## 독립 검사

- synthesize.py가 하한 증명에 쓸 잠재함수 후보를 다시 만든다. 탐색 한도에 도달해 필요한 후보를 못 찾으면 실패한다. 검증은 Certificates.lean과 Amortize.lean의 증명에 의존한다.
- StreamRows.lean의 144행을 streamcheck.py가 독립적인 유리수 계산과 비교한다. 닫힌 통신류의 정상분포와 흡수 확률, 도달 가능한 순환의 최대 평균을 구하고 576개 시작 조건의 하한을 점검한다. 1비트와 3비트 정책, 잘못된 갱신, CSV도 확인한다.
- negative.py는 홀짝 갱신을 단순 덮어쓰기로 교체하고, 시프트의 두 칸을 같은 값으로 설정하고, 하한 후보와 CSV를 각각 바꾼다. 네 경우 모두 예측한 단계에서 거부돼야 한다.
- 앞선 게임, 관측, 역량 조합, 단일 요청 모델과 회귀 검사도 포함한다. 운영 서비스나 저장소의 설정을 변경하지 않는다.
