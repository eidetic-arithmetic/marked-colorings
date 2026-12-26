"""Four weighted columns outside a path on eight points. See Lower-Path.md."""

from lower16_split import MARKS, family_clauses, subsets, verify


def independent(vertices=(1, 2, 4, 8, 16, 32, 64, 128)):
    """Nonempty independent sets. Vertices are individual bits."""
    for i, bit in enumerate(vertices):
        yield bit
        for tail in independent(vertices[i+2:]):
            yield bit | tail


def clauses(path):
    traces = set(independent(path))
    assert [sum(t.bit_count() == j for t in traces) for j in range(1, 5)] == [8, 21, 20, 5]
    family = {t | b for t in traces for b in subsets(MARKS, 5-t.bit_count())}
    assert len(family) == 232
    return family_clauses(family)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("clauses, checked additions", verify(tuple(1 << i for i in range(8)), clauses))
