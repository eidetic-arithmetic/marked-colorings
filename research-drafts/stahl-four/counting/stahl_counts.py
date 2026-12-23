"""Exact integer certificates for the necessary condition in dossiers/stahl-counts.md."""
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
# (set size, remainder, missing colors, first n covered by the difference certificate)
CASES = [(s, 2, 1, 18 if s == 6 else 2*s+1) for s in range(3, 7)]
CASES += [(s, 1, 1, 3*s+1) for s in range(3, 12)] + [(12, 1, 1, 46), (13, 1, 1, 56)]
CASES += [(4, 3, 1, 33), (4, 3, 2, 26), (4, 3, 3, 33),
          (5, 3, 3, 40), (6, 3, 3, 40), (7, 2, 1, 28), (7, 2, 2, 32)]


def certificate(s, r, loss, start):
    assert 1 <= r < s and loss >= 1 and start >= 2*s+1

    def terms(n):
        star = comb(n-1, s-1)
        deficit = comb(n-s-1, s-1) - 1
        assert deficit > 0
        a = r*n - s*(2*r+loss)
        return s*deficit, a*star

    def polynomial(n):
        price, budget = terms(n)
        return (n-2*r)*price - budget

    # Degree at most s. Newton expansion at "start" is valid at every
    # subsequent integer with coefficients given by these first differences.
    seq = [polynomial(start+j) for j in range(s+1)]
    delta = []
    while seq:
        delta.append(seq[0])
        seq = [b-a for a, b in zip(seq, seq[1:])]
    assert delta[0] > 0 and min(delta) >= 0
    for j in (0, 1, 9, 1000):
        assert polynomial(start+j) == sum(v*comb(j, i) for i, v in enumerate(delta))

    pending = []
    for n in range(2*s+1, start):
        price, budget = terms(n)
        limit = budget // price
        # Also derive the budget directly as total spare incidences.
        # q cancels, so this identity applies for all q.
        for q in (1, 2, 12):
            slack = (q*n-2*r-loss)*comb(n-1, s-1) - (q*s-r)*comb(n, s)
            assert budget == s*slack
        assert (limit >= n-2*r) == (polynomial(n) <= 0)
        if polynomial(n) <= 0:
            Q = limit-n+2*r+loss+1
            assert Q >= 2
            pending.append((s, r, loss, n, limit, Q, Q*s-r, Q*n-2*r-loss+1))
    return delta, pending


def main():
    table = ["s\tr\tmissing\tn\tmax_nonstar\tQ\tfold\tneeded_lower_bound"]
    for args in CASES:
        delta, pending = certificate(*args)
        print(args, "differences", delta, "possible first orders", [row[3] for row in pending])
        if args[:3] == (4, 3, 1):
            assert [row[3] for row in pending] == list(range(10, 33))
            assert max(row[6] for row in pending) == 21
            assert pending[1] == (4, 3, 1, 11, 7, 4, 13, 38)
        elif args[:3] == (4, 3, 2):
            assert [row[3] for row in pending] == list(range(13, 26))
        elif args[:3] == (12, 1, 1):
            assert [row[3] for row in pending] == list(range(39, 46))
        elif args[:3] == (13, 1, 1):
            assert [row[3] for row in pending] == list(range(41, 56))
        elif args[:3] == (7, 2, 1):
            assert [row[3] for row in pending] == list(range(19, 28))
        else:
            assert not pending
        table.extend("\t".join(map(str, row)) for row in pending)
    expected = HERE / "evidence/stahl-tests.tsv"
    text = "\n".join(table) + "\n"
    if expected.exists():
        assert text == expected.read_text()
    else:
        expected.write_text(text)


if __name__ == "__main__":
    main()
