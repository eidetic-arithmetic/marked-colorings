"""Degree count for an untouched exterior four-class. See Four-Pivots.md."""
from collections import Counter
from terminal_accounting import options


def saving(a, c):
    # The sixth coefficient is irrelevant since a=6 forces c=1.
    return 2400-(7-a-c)*(0, 480, 300, 200, 150, 120, 0)[a]


def low(t, e):
    """Degree multisets whose discount does not reach the full rate."""
    choices = []
    for a in range(max(1, e), t+e):
        for c in range(1, t+e-a):
            w = a*c*(2*(saving(a, c)+saving(c, a))-4170)
            choices.append((w, (a, c)))
    choices.sort()

    def visit(start, weight, profile):
        remaining = t-len(profile)
        if not remaining:
            assert weight < 0
            yield tuple(sorted(profile))
            return
        for j in range(start, len(choices)):
            w, degree = choices[j]
            if weight+remaining*w >= 0:
                return
            yield from visit(j, weight+w, profile+(degree,))

    yield from visit(0, 0, ())


def exceptions():
    for b in range(4):
        n = 8-b
        blocks = options(4, b)
        for t in range(3, n+1):
            for e in range(max(0, 5-t), n-t+1):
                for profile in low(t, e):
                    twice_m = sum(a*c for a, c in profile)
                    if twice_m % 2 or twice_m < 6:
                        continue
                    m = twice_m//2
                    first = sum(a-e for a, c in profile)
                    second = sum(c for a, c in profile)
                    if first % 2 or second % 2 or not first or second < 2*(t-1):
                        continue
                    if not e and first < 2*(t-1):
                        continue
                    missing = t*(2*n-t-1)//2 - (first+second)//2 - e*t
                    discount = sum(a*c*(saving(a, c)+saving(c, a)) for a, c in profile)
                    if not b and missing >= 14 and discount >= 3408*m:
                        continue
                    for f, shadow, neighbors in blocks:
                        mass = {(4, 1): neighbors*t, (3, 2): missing*shadow}
                        mass[b, 5-b] = max(mass.get((b, 5-b), 0), m*f)
                        if sum(mass.values()) <= 89:
                            yield b, t, e, profile, f


if __name__ == '__main__':
    rows = list(exceptions())
    assert rows == [(0, t, 1, ((1, 2),)*(t-2)+((2, 1),)*2, 1) for t in range(4, 8)]
    for b, t, e, profile, f in rows:
        print(b, t, e, dict(Counter(profile)), f)
