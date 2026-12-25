"""두 비용 모형에서 64개 제어기의 모든 시작점을 독립 계산하고 Lean 잠재함수를 재생성합니다."""
import argparse
import csv
import io
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

sys.dont_write_bytecode = True
from streamcheck import nominal, reachable, cycles, check

ROOT = Path(__file__).resolve().parent
BITS = (0, 1)
SCALE = 24


def graph(update, read, discount):
    # 정점 번호는 저장 코드 × 2 + 실제 직전 비트입니다.
    edges = {}
    for s in range(4):
        q, p = divmod(s, 2)
        edges[s] = []
        for x in BITS:
            r = update[2*q+x]
            miss = 1 if discount and (p, x) == (0, 1) else 2
            edges[s].append((2*r+x, miss if read[r] != p else 0))
    return edges


def rates(edges):
    reach = {s: reachable(edges, s) for s in edges}
    m = nominal(edges, reach)
    w = {s: max(cycles(edges, s, s, {s}, 0), default=F(0)) for s in edges}
    return [(m[s], max(w[t] for t in reach[s])) for s in range(4)]


def lower(edges, target, worst):
    # 유한 반복은 하한 증명서 탐색에만 사용합니다. 실제 검증은 Lean이 수행합니다.
    h = [0]*4
    for _ in range(100):
        nxt = []
        for s in range(4):
            branch = [cost*SCALE + h[t] for t, cost in edges[s]]
            rhs = max(branch) if worst else sum(branch)//2
            nxt.append(min(h[s], rhs - target))
        if nxt == h:
            return "quad " + " ".join(str(x-min(h)) for x in h)
        h = nxt
    raise ValueError("잠재함수를 찾지 못했습니다.")


def calculate():
    out = io.StringIO(newline="")
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["U00", "U01", "U10", "U11", "D0", "D1"] +
                    [f"{metric}_{q}{p}" for q, p in product(BITS, repeat=2)
                     for metric in ("mean", "worst", "symmetric_mean", "symmetric_worst")])
    records = []
    opt = [set(), set()]
    for u, d in product(product(BITS, repeat=4), product(BITS, repeat=2)):
        graph1, graph2 = graph(u, d, True), graph(u, d, False)
        actual, sym = rates(graph1), rates(graph2)
        writer.writerow(list(u+d) + [z for a, b in zip(actual, sym) for z in a+b])
        m, w = (min(x[i] for x in actual) for i in BITS)
        check(m >= F(2, 3) and w >= F(3, 2), "비용 하한 오류")
        check(all(x >= F(2, 3) and y == 2 for x, y in sym), "대칭 대조군 하한 오류")
        if m == F(2, 3):
            opt[0].add(u)
        if w == F(3, 2):
            opt[1].add(u)
        if u == (0, 1, 0, 0) and d == (1, 0):
            check(set(actual+sym) == {(F(2, 3), 2)}, "평균 최적 대표 오류")
        if u == (0, 1, 0, 1) and d == (0, 1):
            check(set(actual) == {(F(3, 4), F(3, 2))}, "최악 최적 대표 오류")
        check((m*SCALE).denominator == (w*SCALE).denominator == 1, "비용 배율 오류")
        g, z = int(m*SCALE), int(w*SCALE)
        h, j = lower(graph1, g, False), lower(graph1, z, True)
        t = lower(graph2, 2*SCALE, True)
        key = ", ".join("true" if v else "false" for v in u+d)
        records.append(f"  | {key} => ⟨{g}, {z}, {h}, {j}, {t}⟩")
    check(len(records) == 64 and len(opt[0]) == 4 and len(opt[1]) == 3 and not opt[0] & opt[1],
          "압축기 최적 집합 오류")
    return records, out.getvalue().encode("utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--write", action="store_true", help="track2.csv 파일을 생성하거나 갱신합니다.")
    args = parser.parse_args()
    rows, data = calculate()
    source = (ROOT / "T2Data.lean").read_text(encoding="utf-8")
    check(rows == [s for s in source.splitlines() if s.startswith("  | ")],
          "T2Data.lean 잠재함수가 재생성 결과와 다릅니다.")
    path = ROOT / "track2.csv"
    if args.write:
        path.write_bytes(data)
    check(path.read_bytes() == data, "track2.csv 수치가 재계산 결과와 다릅니다.")
    print("Track 2 두 모형 × 64개 정책 × 4개 시작점과 잠재함수 64행 대조 통과")
