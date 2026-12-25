"""하한을 증명할 잠재함수 후보를 구하고 Lean 입력 144행과 대조한다."""
import sys
from itertools import product
from pathlib import Path


def potential(step, read, rate, adverse):
    def values(i):
        state, prev = divmod(i, 2)
        for x in (0, 1):
            j = step[state * 2 + x]
            cost = 3 if read[j] == 2 else 1 if read[j] == prev else 5
            yield 3 * cost + h[2*j + x]

    # 반복 횟수는 증명 후보를 찾는 데만 사용한다. 실패 시 검증은 중단된다.
    h = [0] * 4
    for _ in range(80):
        new = []
        for i in range(4):
            a, b = values(i)
            rhs = max(a, b) if adverse else (a+b) // 2
            new.append(min(h[i], rhs - rate))
        if new == h:
            return [v - min(h) for v in h]
        h = new
    return None


def row(step, read):
    pairs = [(7, 15), (8, 12), (9, 9)] if read[0] != read[1] else [(9, 9)]
    for g, w in pairs:
        h = potential(step, read, g, False)
        j = potential(step, read, w, True)
        if h and j:
            digits = ['true ' if x else 'false' for x in step]
            digits += [('.zero  ', '.one   ', '.general')[x] for x in read]
            hs = ' '.join(map(str, h))
            js = ' '.join(map(str, j))
            return '  | ' + ', '.join(digits) + f' => ⟨{g}, {w:2}, quad {hs}, quad {js}⟩'
    raise ValueError(f'잠재함수 후보를 찾을 수 없습니다. {step} {read}')


if __name__ == "__main__":
    rows = [row(t, r) for t in product(range(2), repeat=4) for r in product(range(3), repeat=2)]
    path = Path(__file__).with_name('PotentialData.lean')
    actual = [s for s in path.read_text(encoding="utf-8").splitlines() if s.startswith('  | ')]
    if rows != actual:
        sys.exit("PotentialData.lean 하한 후보가 재생성 결과와 다릅니다.")
    print("잠재함수 후보 144행 재생성 일치")
