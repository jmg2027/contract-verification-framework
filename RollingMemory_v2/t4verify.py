"""고정 환경의 증명서 한 건을 읽기 전용으로 대조한다. 탐색·LP·코드 생성 파일 쓰기는 없다.

실제 무한 지평 정리는 T4Result.lean을 Lean 커널로 별도 검사해야 한다.
"""
import argparse
import csv
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
SYSTEM_SHA256 = "369fde2ec514b77e2b01749b06ac955be3e9feab90c32e88ee30d0ccf68c2989"
KEYS = {"scale", "mean", "worst", "H", "J", "lead", "cycle", "update", "read",
        "mode", "thresholds", "denominator"}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    data = {}
    for name, value in items:
        check(name not in data, f"중복 JSON 키 {name!r}")
        data[name] = value
    return data


def natural(x, name, limit=None):
    # Python에서 bool은 int의 하위 타입이므로 자료형까지 엄격하게 확인한다.
    check(type(x) is int and x >= 0 and (limit is None or x <= limit),
          f"범위 또는 자료형 오류 {name}")


def vector(xs, name, length, limit=None):
    check(type(xs) is list and len(xs) == length, f"벡터 길이 오류 {name}")
    for i, x in enumerate(xs):
        natural(x, f"{name}[{i}]", limit)


def validate(c):
    check(type(c) is dict and set(c) == KEYS, "JSON 필드 누락 또는 추가")
    for field in ("scale", "mean", "worst", "denominator"):
        natural(c[field], field)
    check(c["denominator"] == 80, "명목 확률 분모 불일치")
    check(c["scale"] > 0 and c["scale"] % 4 == 0, "비용 분모는 양의 4의 배수여야 함")
    for field in ("H", "J"):
        vector(c[field], field, 16)
    vector(c["read"], "read", 8, 2)
    vector(c["mode"], "mode", 2, 3)
    vector(c["thresholds"], "thresholds", 2, 8)
    for key in ("lead", "cycle", "update"):
        check(type(c[key]) is list, f"목록 자료형 오류 {key}")
    check(c["cycle"] and len(c["update"]) == 8, "빈 순환 또는 갱신표 크기 오류")
    for field in ("lead", "cycle"):
        for i, event in enumerate(c[field]):
            vector(event, f"{field}[{i}]", 3, 1)
    up, down = c["mode"]
    lo, hi = c["thresholds"]
    check((up == down == 0 or min(up, down) == 1) and lo <= hi, "갱신 모드 또는 임계값 오류")
    for q, row in enumerate(c["update"]):
        vector(row, f"update[{q}]", 2, 7)
        expected = ([max(0, q-down), min(7, q+up)] if up
                    else [(2*q) % 8, (2*q+1) % 8])
        check(row == expected, f"갱신표와 mode 불일치 q={q}")
        check(c["read"][q] == (0 if q < lo else 1 if q >= hi else 2),
              f"출력표와 thresholds 불일치 q={q}")


def audit(c):
    # T4System의 32개 닫힌 상태와 8개 외란을 직접 확인한다.
    def edge(state, event):
        w, _, q = state
        d, x, flip = event
        k = c["update"][q][x]
        nxt = (w ^ flip, d, k)
        action = c["read"][k]
        unit = (10 if action == 2 else 4 if action == w else 20)
        unit += 12 if not w and flip else 0
        check(d + (1 - nxt[1]) == 1 and 4 <= unit <= 32, "효과 또는 비용 범위 위반")
        weight = (3 if x == w else 1) * (1+w if flip else 9-w)
        return nxt, weight, unit * (c["scale"] // 4)

    def label(key, state):
        return c[key][8*state[0] + state[2]]

    for s in product(range(2), range(2), range(8)):
        weight = average = 0
        for e in product(range(2), repeat=3):
            nxt, p, cost = edge(s, e)
            weight += p
            average += p * (cost + label("H", nxt))
            check(cost + label("J", nxt) <= c["worst"] + label("J", s),
                  f"최악 경로 상한 위반 {s}, {e}")
        check(weight == c["denominator"], f"정규화 위반 {s}")
        check(average == weight * (c["mean"] + label("H", s)), f"명목 등식 위반 {s}")
    state = (0, 0, 7)
    for e in c["lead"]:
        state, _, _ = edge(state, e)
    origin = state
    amount = 0
    for e in c["cycle"]:
        state, _, cost = edge(state, e)
        amount += cost
    check(state == origin and amount == len(c["cycle"]) * c["worst"], "닫힌 최악 순환 불일치")


def files(c):
    check(hashlib.sha256((ROOT / "T4System.lean").read_bytes()).hexdigest() == SYSTEM_SHA256,
          "T4System.lean 고정 환경 변경")
    # 오직 검증된 정수와 정수 목록만 고정 렌더러에 보낸다.
    was_disabled = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(ROOT))
    try:
        from t4render import lean
    finally:
        sys.path.pop(0)
        sys.dont_write_bytecode = was_disabled
    check(lean(c).encode("utf-8") == (ROOT / "T4Candidate.lean").read_bytes(),
          "JSON 및 T4Candidate.lean 바이트 불일치")
    theorem = " ".join((ROOT / "T4Result.lean").read_text(encoding="utf-8").split())
    signatures = [f'graph = close (env {c["scale"] // 4}) policy',
                  f'graph.den = {c["denominator"]} ∧ graph.scale = {c["scale"]} ∧',
                  f'certificate.low = {c["mean"]} ∧ certificate.high = {c["mean"]} ∧',
                  f'certificate.worstLo = {c["worst"]} ∧ certificate.worstHi = {c["worst"]} :=']
    check(all(s in theorem for s in signatures), "T4Result.lean 단위 또는 정리 상수 불일치")
    mean = Fraction(c["mean"], c["scale"])
    worst = Fraction(c["worst"], c["scale"])
    rates = [mean, worst, (4*mean+worst)/5]
    up, down = c["mode"]
    mode = f"up{up}_down{down}" if up else "shift"
    with (ROOT / "track4.csv").open(newline="", encoding="utf-8") as f:
        records = csv.reader(f, strict=True)
        check(next(records, []) == "rank policy lo hi nominal adversarial mix20 nominal_dec adversarial_dec mix20_dec".split(),
              "track4.csv 헤더 불일치")
        row = [1, mode, *c["thresholds"], *rates] + [f"{float(x):.9f}" for x in rates]
        check(next(records, []) == list(map(str, row)), "track4.csv 첫 행과 증명서 불일치")
    print(f"Track 4 후보 한 건, 256개 전이, 명목 {mean}, 최악 {worst}, 혼합 {rates[-1]} 일치")
    print("검색 순위·나머지 후보는 이 검사에서 제외합니다. 증명은 T4Result.lean 빌드로 검사합니다.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--check", action="store_true", help="기본 동작과 같은 읽기 전용 대조")
    parser.parse_args()
    try:
        c = json.loads((ROOT / "t4candidate.json").read_text(encoding="utf-8"),
                       object_pairs_hook=unique)
        validate(c)
        audit(c)
        files(c)
    except (ValueError, OSError, csv.Error, RecursionError) as e:
        parser.exit(1, f"Track 4 검증 실패. {e}\n")


if __name__ == "__main__":
    main()
