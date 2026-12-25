# RollingMemory v2

첫 문서는 RollingMemory_v2.md입니다. 이번 버전의 공개 정리는 386개이며, 기존 Lean 소스와 공개 정리 179개를 그대로 포함합니다. V1Guide.md는 원본의 실행 안내를 보존한 자료입니다. 현재 실행 방법은 아래와 같습니다.

## 로컬 검사

압축을 해제한 디렉터리에서 Python 3.9 이상, 로컬 Lean 4와 각 배포판의 Std만 사용합니다. 기본 검증은 네트워크를 호출하거나 패키지를 설치하지 않습니다.

```sh
python3 -B verify.py --both --logs local-logs
```

두 실행 파일은 기본적으로 아래 경로에서 찾습니다. 경로가 다르면 두 환경변수를 지정합니다.

```sh
export LEAN_416="$HOME/.elan/toolchains/leanprover--lean4---v4.16.0/bin/lean"
export LEAN_433="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
python3 -B verify.py --both
```

한 버전만 검사하려면 `python3 -B verify.py /absolute/path/to/lean`을 사용합니다. 인자 없이 실행하면 PATH의 lean을 사용합니다. 전체 검사는 독립적인 표 대조와 탐색 재현, 새 임시 폴더에서의 빌드, 공개 정리 공리 감사, 격리 사본 오류 주입 순으로 결과를 확인합니다. 기본 오류 주입은 버전당 8건입니다. 기존 버전의 추가 회귀 시험은 `python3 -B negative.py "$LEAN_416"`처럼 실행할 수 있습니다.

## 후보 하나만 검증

```sh
python3 -B verify.py --both --track4-only
```

이 명령은 후보를 찾지 않습니다. 고정된 환경과 증명서의 일치 여부, Track 4 모듈 7개, 공개 정리 13개, 오류 주입 3건을 검사합니다. T4API.lean의 `T4.certify`가 일반 진입점이고 T4Report.lean이 적용 사례입니다. 다른 환경을 쓸 때에는 새 모듈에 환경과 정책, 증명서 데이터를 정의하고 외란의 완전한 열거를 증명합니다. T4System.lean의 다이제스트를 확인하는 t4verify.py는 동봉된 실험에 전용입니다.

## 탐색기와 근거 자료

- `python3 -B t4build.py`로 270개 후보를 다시 탐색해 저장한 결과와 비교합니다. `--write`를 추가할 때만 T4Candidate.lean, t4candidate.json, track4.csv를 덮어씁니다.
- track1_mealy.csv, track1_random.csv, stream_frontier.csv, track2.csv, track3.csv, track4.csv, nlc.csv에 수치 및 계약 결과가 있습니다. track3.csv의 정보량과 track4.csv의 소수 열은 참고값입니다.
- theorem_index.csv에는 각 정리의 그룹과 모듈과 정규 이름이 있습니다. theorems.txt는 공개 이름만 기록합니다. modules.py가 모듈 순서를 정의합니다.
- validation 폴더에 배포본의 버전별 전체 공리 감사 기록과 오류 주입 결과를 보관합니다. 검증 실행은 기존 성공 기록을 읽지 않습니다.
