"""한 요청이 미실행이라는 조건에서 512개 재시도 메뉴를 독립적으로 검사한다."""
import argparse
import csv
import io
import sys
from decimal import Decimal
from itertools import compress, product
from pathlib import Path
from typing import NamedTuple

OUTPUT = Path(__file__).with_name("bit_frontier.csv")
WEIGHTS = (60, 12, 8, 6, 5, 4, 3, 2)
FIELDS = ("codes", "ties", "nominal", "robust", "peak", "variance", "p_gt3")


class Menu(NamedTuple):
    retries: tuple[int, ...]
    mean100: int
    robust500: int
    peak: int
    var10000: int
    tail100: int


def evaluate(retries: tuple[int, ...]) -> Menu:
    # 각 힌트에서 선택 가능한 경로 중 가장 싼 것을 쓴다. 0번은 기실행 전용이다.
    costs = [min(3 if cmd == 1 else 1 if cmd == hint else 5 for cmd in retries)
             for hint in range(2, 10)]
    mean = sum(p * x for p, x in zip(WEIGHTS, costs))
    second = sum(p * x * x for p, x in zip(WEIGHTS, costs))
    tail = sum(p for p, x in zip(WEIGHTS, costs) if x > 3)
    # 임의 분포의 질량을 모두 최고 비용 힌트에 모으면 최악 기대값에 도달한다.
    peak = max(costs)
    return Menu(retries, mean, 4 * mean + 100 * peak, peak, 100 * second - mean**2, tail)


def select(options: list[Menu], robust_first: bool) -> tuple[Menu, list]:
    def score(m):
        return (m.robust500, m.mean100) if robust_first else (m.mean100, m.robust500)

    # 두 비용이 모두 동률이면 짧은 메뉴, 코드 사전순으로 대표를 고른다.
    best = min(options, key=lambda m: (score(m), len(m.retries), m.retries))
    ties = sum(score(m) == score(best) for m in options)
    codes = "|".join(map(str, (0,) + best.retries))
    # 분산과 초과확률은 명목 분포 기준이다. 비교가 끝난 후에만 단위를 변환한다.
    return best, [codes, ties, Decimal(best.mean100) / 100, Decimal(best.robust500) / 500,
                  best.peak, Decimal(best.var10000) / 10000, Decimal(best.tail100) / 100]


def calculate() -> tuple[bytes, list[tuple[int, ...]]]:
    if len(WEIGHTS) != 8 or sum(WEIGHTS) != 100 or min(WEIGHTS) < 0:
        raise ValueError("힌트 분포가 올바르지 않습니다.")
    menus = [tuple(compress(range(1, 10), flags)) for flags in product((0, 1), repeat=9)]
    scores = [evaluate(menu) for menu in menus if menu]
    table = io.StringIO(newline="")
    writer = csv.writer(table, lineterminator="\n")
    writer.writerow(["bits", "capacity", "feasible_menu_count"] +
                    [f"{obj}_{field}" for obj in ("mean_best", "robust_best") for field in FIELDS])
    lean_rows = []
    for bits in range(6):
        capacity = 2**bits
        options = [m for m in scores if 1 + len(m.retries) <= capacity]
        meta = [bits, capacity, len(options)]
        if bits == 0:
            # 기실행 전용 코드 하나를 예약하면 재시도할 공간이 없다.
            writer.writerow(meta + [""] * (2 * len(FIELDS)))
            continue
        a, mean_row = select(options, False)
        r, robust_row = select(options, True)
        writer.writerow(meta + mean_row + robust_row)
        lean_rows.append((bits, a.mean100, a.robust500, r.mean100, r.robust500, len(options)))
    return table.getvalue().encode("utf-8"), lean_rows


def check_lean(stream, expected: list[tuple[int, ...]]) -> None:
    rows = list(csv.reader(stream, strict=True))
    if len(rows) != len(expected):
        raise ValueError(f"Lean 출력은 {len(expected)}행이어야 합니다. 입력은 {len(rows)}행입니다.")
    for index, (raw, want) in enumerate(zip(rows, expected), 1):
        fields = [field.strip() for field in raw]
        if len(fields) != 6 or any(not (s.isascii() and s.isdecimal()) for s in fields):
            raise ValueError(f"Lean 출력 {index}행에 음이 아닌 정수 6개가 필요합니다.")
        got = tuple(map(int, fields))
        if got != want:
            raise ValueError(f"Lean 출력 {index}행 불일치. 입력 {got}, 재계산 {want}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--write", action="store_true", help="표준입력 대조 없이 CSV를 생성하거나 갱신합니다.")
    args = parser.parse_args()
    try:
        content, expected = calculate()
        if args.write:
            OUTPUT.write_bytes(content)
            print(f"{OUTPUT.name} 파일을 저장했습니다.")
            return
        check_lean(sys.stdin, expected)
        if OUTPUT.read_bytes() != content:
            raise ValueError(f"{OUTPUT.name} 파일이 재계산 결과와 다릅니다.")
    except (OSError, ValueError, csv.Error) as exc:
        parser.exit(1, f"{exc}\n")
    print(f"Lean 출력 5행과 {OUTPUT.name}의 0~5비트 계산이 모두 일치합니다.")


if __name__ == "__main__":
    main()
