"""독립 유리수 검사. --lean은 표준입력의 제어기 144개와 비용 하한을 추가로 대조한다."""
import argparse
import csv
import io
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

OUTPUT = Path(__file__).with_name("stream_frontier.csv")
BIT = (0, 1)
TARGET = {"fast": (F(7, 3), F(5)), "hedge": (F(8, 3), F(4)), "flat": (F(3), F(3))}
REPS = {"fast": (0, 1, 0, 0, 1, 0), "hedge": (0, 1, 0, 0, 2, 0),
        "flat": (0, 0, 0, 0, 2, 2)}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def solve(matrix, rhs):
    """가우스 소거로 정방 연립방정식을 정확하게 푼다."""
    rows = [list(map(F, row)) + [F(y)] for row, y in zip(matrix, rhs)]
    n = len(rows)
    for i in range(n):
        pivot = next((j for j in range(i, n) if rows[j][i]), None)
        check(pivot is not None, "선형계의 해가 유일하지 않습니다.")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                rows[j] = [u - rows[j][i] * v for u, v in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def reachable(graph, start):
    seen, stack = {start}, [start]
    while stack:
        for v, _ in graph[stack.pop()]:
            if v not in seen:
                stack.append(v)
                seen.add(v)
    return frozenset(seen)


def nominal(graph, reach):
    """독립 공정 비트 아래 장기 시간평균의 기댓값. 주기적·다중 폐쇄류도 허용한다."""
    def prob(u, v):
        return F(sum(w == v for w, _ in graph[u]), 2)

    values = {}
    for group in set(reach.values()):
        # 모든 정점에서 도달 집합이 같은 경우에만 닫힌 통신류다.
        if any(reach[u] != group for u in group):
            continue
        nodes = sorted(group)
        matrix = [[prob(u, v) - int(u == v) for u in nodes] for v in nodes[1:]]
        pi = solve(matrix + [[1] * len(nodes)], [0] * (len(nodes) - 1) + [1])
        check(sum(pi) == 1 and min(pi) > 0, "정상분포 오류")
        avg = sum(p * sum(c for _, c in graph[u]) / 2 for u, p in zip(nodes, pi))
        values.update(dict.fromkeys(nodes, avg))
    # 일시 상태의 유한 초기 비용은 사라진다. 각 폐쇄류에 흡수될 확률을 반영한다.
    transient = [u for u in graph if u not in values]
    matrix = [[int(u == v) - prob(u, v) for v in transient] for u in transient]
    rhs = [sum(prob(u, v) * cost for v, cost in values.items()) for u in transient]
    values.update(zip(transient, solve(matrix, rhs)))
    return values


def cycles(graph, start, u, seen, total):
    """반복 가능한 단순 순환을 열거한다. 무한 입력의 최악 평균은 도달 가능한 최대 순환 평균이다."""
    for v, loss in graph[u]:
        if v == start:
            yield F(total + loss, len(seen))
        elif v not in seen:
            yield from cycles(graph, start, v, seen | {v}, total + loss)


def evaluate(step, read):
    # 정점은 (저장 코드, 직전 신호)다. 행동은 새 신호로 갱신한 코드에서 읽는다.
    graph = {}
    for s, prev in product(range(len(read)), BIT):
        edges = []
        for x in BIT:
            t = step[2 * s + x]
            a = read[t]
            edges.append(((t, x), 3 if a == 2 else 1 if a == prev else 5))
        graph[s, prev] = edges
    reach = {u: reachable(graph, u) for u in graph}
    mean = nominal(graph, reach)
    local = {u: max(cycles(graph, u, u, {u}, 0), default=F(0)) for u in graph}
    return {u: (mean[u], max(local[v] for v in reach[u])) for u in graph}


def dominated(pair):
    return any(m <= pair[0] and w <= pair[1] for m, w in TARGET.values())


def verify_shift():
    # 0비트에는 코드가 하나뿐이므로 두 종류의 기실행 여부를 함께 표현할 수 없다.
    for status in BIT:
        check(not all(status == d for d in BIT), "0비트가 두 상태를 모두 표시했습니다.")
    # 3비트의 위에서부터 기실행 여부, 직전 신호, 현재 신호를 저장한다.
    def step(s, d, x):
        return 4 * d + 2 * (s % 2) + x

    for s, d, x, e, y in product(range(8), BIT, BIT, BIT, BIT):
        t = step(s, d, x)
        check(t // 4 == d and t % 4 == step(s % 4, 0, x), "상태 표시 또는 경로 투영 오류")
        check((step(t, e, y) // 2) % 2 == x, "직전 신호 보존 실패")
    # 위 검사를 거쳐 기실행 여부와 독립적인 아래 두 비트의 그래프만 계산한다.
    read = (0, 0, 1, 1)
    shift = evaluate([step(s, 0, x) for s, x in product(range(4), BIT)], read)
    check(set(shift.values()) == {(1, 1)}, "3비트 목표 비용 불일치")
    # 잘못된 갱신은 현재 비트를 두 칸 모두에 쓴다. 교대 입력에서 계속 빗나간다.
    wrong = evaluate([3 * x for _, x in product(range(4), BIT)], read)
    check(set(wrong.values()) == {(3, 5)}, "잘못된 갱신을 검출하지 못했습니다.")
    return shift[0, 0]


def compute():
    single = {r: evaluate((0, 0), (r,)) for r in range(3)}
    for r, outcomes in single.items():
        check(set(outcomes.values()) == {(3, 3 if r == 2 else 5)}, "한 상태 정책 비용 오류")
    results = {}
    for step in product(BIT, repeat=4):
        for read in product(range(3), repeat=2):
            key = step + read
            results[key] = evaluate(step, read)
            for start, pair in results[key].items():
                check(dominated(pair), f"지배되지 않는 비용 발견 {key} {start} {pair}")
    check(len(results) == 144, "두 상태 정책 열거 누락")
    # 목표값과 무관하게 수치 결과에서 직접 비지배 비용 쌍을 추출한다.
    pairs = {pair for outcomes in results.values() for pair in outcomes.values()}
    frontier = {p for p in pairs if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in pairs)}
    check(frontier == set(TARGET.values()), "비지배 비용 쌍이 세 대표와 일치하지 않습니다.")
    reps = {}
    for name, key in REPS.items():
        check(set(results[key].values()) == {TARGET[name]}, f"{name} 시작점별 목표 비용 오류")
        reps[name] = results[key][0, 0]
    reps["shift"] = verify_shift()
    return results, reps


def render(reps):
    out = io.StringIO(newline="")
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["policy", "bits", "nominal", "adversarial", "alpha20", "alpha25", "alpha40"])
    for name, (m, w) in reps.items():
        bits = {"flat": 1, "fast": 2, "hedge": 2, "shift": 3}[name]
        writer.writerow([name, bits, m, w] + [m + F(a, 100) * (w - m) for a in (20, 25, 40)])
    return out.getvalue().encode("utf-8")


def verify_lean(stream, results):
    # n00,n01,n10,n11,r0,r1,명목하한×3,적대하한×3. 각 조합은 정확히 한 번 나와야 한다.
    seen = set()
    for i, row in enumerate(csv.reader(stream, strict=True), 1):
        fields = [s.strip() for s in row]
        check(len(fields) == 8 and all(s.isascii() and s.isdecimal() for s in fields),
              f"{i}행은 음이 아닌 정수 8개여야 합니다.")
        nums = tuple(map(int, fields))
        key, bounds = nums[:6], (F(nums[6], 3), F(nums[7], 3))
        check(key in results and key not in seen, f"{i}행에 미등록 또는 중복 정책 {key}")
        seen.add(key)
        check(dominated(bounds), f"{i}행의 하한으로 지배를 보일 수 없습니다. {bounds}")
        for start, (m, w) in results[key].items():
            check(bounds[0] <= m and bounds[1] <= w, f"{i}행 하한 초과 {key} {start} {bounds} {(m, w)}")
    check(seen == set(results), f"정책 {144 - len(seen)}개가 빠졌습니다.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--lean", action="store_true", help="표준입력의 하한을 정책별로 대조합니다.")
    parser.add_argument("--write", action="store_true", help="CSV를 생성하거나 갱신합니다.")
    args = parser.parse_args()
    try:
        results, reps = compute()
        if args.lean:
            verify_lean(sys.stdin, results)
        data = render(reps)
        if args.write:
            OUTPUT.write_bytes(data)
        check(OUTPUT.read_bytes() == data, f"{OUTPUT.name} 파일이 재계산 결과와 다릅니다.")
    except (ValueError, OSError, csv.Error) as exc:
        parser.exit(1, f"{exc}\n")
    print("두 상태 144개, 한 상태 3개, 모든 시작점, 3비트 갱신, CSV 검사 통과" +
          (". Lean 하한 144행 대조 통과" if args.lean else ""))


if __name__ == "__main__":
    main()
