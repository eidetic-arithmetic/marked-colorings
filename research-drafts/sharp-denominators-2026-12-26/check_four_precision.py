"""Integral pivots and the local report patterns in four-precision.tex."""

from itertools import permutations, product


def pivots(h):
    # Work with the internal coordinates after the pin changes.
    odd = [1 << (2 * j) for j in range(h)]
    even = [x << 1 for x in odd]
    a = [sum(odd[:i]) + sum(even[i:]) for i in range(h + 1)]
    b = [sum(even[:i]) + sum(odd[i+1:]) for i in range(h)]
    for i in range(h):
        assert (a[i] ^ a[i+1]) == odd[i] | even[i]
        assert a[i+1] & odd[i]
        # A_0 - B_i + sum_{j>i} (A_{j+1} - A_j) = e_i.
        for bit in odd + even:
            def count(mask):
                return int(bool(mask & bit))
            assert (count(a[0]) - count(b[i]) + count(a[h])
                    - count(a[i+1])) == (bit == even[i])
    return 2*h


def reports():
    # Class order X,Y,Z. An arrow occupies its named parity.
    # None is the fully blocked case. Only the edge F -> H
    # can see two exceptional endpoints.
    x, y, z = range(3)
    choices = 0
    for send, receive in product([False, True], repeat=2):
        layer = (y if send else z, None, x)
        following = (y, x if receive else z, y)
        later = (z, None, x)
        repeat = (y, z, y)
        for t, (a, b) in enumerate(zip((layer, following, later, repeat),
                                        (following, later, repeat, later))):
            conflicts = []
            for i, j in permutations(range(3), 2):
                if b[j] is None:
                    assert a[i] == j
                elif a[i] == j and b[j] == i:
                    conflicts.append((i, j))
            assert conflicts == ([(x, y)] if not t and send and receive else [])
            choices += 1
    return choices


def orientation():
    cases = 0
    for grade in range(9):
        for word in product(range(2), repeat=grade):
            for first in range(grade+1):
                # A pin with the prescribed count fixes the counts on
                # the entire alternation, in either order along the path.
                assignment = word + (1,) * first + (0,) * (grade-first)
                counts = [sum(bit ^ parity for bit in assignment)
                          for parity in (0, 1)]
                assert (counts[0] == grade) == (counts == [grade, grade])
                assert (counts[0] == grade) == (first == word.count(0))
                cases += 1
    return cases


if __name__ == "__main__":
    print("Internal pivots:", sum(pivots(h) for h in range(1, 41)))
    print("Report transitions:", reports())
    print("Orientation counts:", orientation())
