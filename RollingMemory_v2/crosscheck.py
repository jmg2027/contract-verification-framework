"""독립 전수 검사. 네 일정과 네 행동을 직접 모사하며 논리식을 사용하지 않는다."""
from itertools import product
from pathlib import Path
import csv
import sys

def wins(c, encode, table):
    observe, memory, stable, fence, quiet, keyed = c
    for schedule in ("lost", "early", "gap", "late"):
        if (schedule == "gap" and stable) or (schedule == "late" and quiet):
            continue
        effect = int(schedule == "early")
        old = encode[effect] if memory else 0
        if schedule == "gap":
            effect += 1
        now = effect if observe else 0
        action = table[old * 2 + now]
        if action == "fence" and not fence:
            return False
        if action == "key" and not keyed:
            return False
        if action in ("retry", "fence"):
            effect += 1
        if action == "key" and effect == 0:
            effect += 1
        if effect > 1:
            return False
        if schedule == "late" and action != "fence":
            if action != "key" or effect == 0:
                effect += 1
        if effect != 1:
            return False
    return True

def flags():
    return product((0, 1), repeat=6)

def main():
    # 진리표 개수는 도달 불가 입력에서만 차이나는 정책도 포함한다.
    tables = list(product(("keep","retry","fence","key"), repeat=4))
    counts = {c:sum(wins(c,e,t) for e in product((0,1),repeat=2) for t in tables) for c in flags()}
    subsets = {c:{i for i,v in enumerate(c) if v} for c in counts}
    frontier = {c for c,n in counts.items() if n and not any(
        counts[d] and subsets[d] < subsets[c] for d in counts)}
    rows = [list(c) + [int(counts[c]>0),int(c in frontier)] for c in flags()]
    actual = [list(map(int,row)) for row in csv.reader(sys.stdin) if row]
    if actual != rows:
        raise SystemExit("Lean과 독립 계산의 64개 행이 일치하지 않습니다.")
    file = Path(__file__).with_name("profiles.csv")
    header = ["O","M","S","F","Q","K","feasible","minimal","winning_tables_of_1024"]
    details = [header]+[r+[counts[tuple(r[:6])]] for r in rows]
    if sys.argv[1:] == ["--write"]:
        with file.open("w",newline="",encoding="utf-8") as f:
            csv.writer(f).writerows(details)
    with file.open(encoding="utf-8",newline="") as f:
        if list(csv.reader(f)) != [list(map(str,r)) for r in details]:
            raise SystemExit("profiles.csv disagrees with the exhaustive search")
    print(f"64 x 1024 = 65536 tables checked, feasible={sum(bool(n) for n in counts.values())}, minimal={len(frontier)}")

if __name__ == "__main__":
    main()
