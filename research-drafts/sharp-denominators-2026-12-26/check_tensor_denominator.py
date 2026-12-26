"""Replay the tensor rectangle construction on compressed integral trial lists."""

from collections import Counter
from itertools import product
from math import lcm, prod

from check_sharp_denominator import intersection, partition, size


FIRST, INTERIOR, BORDER, Y, FILLER = "first", "interior", "border", "y", "filler"
X_TAGS = (FIRST, INTERIOR, BORDER)
FREE_TAGS = (FIRST, BORDER)


def check_spills():
    """Check the n=0 label test, p=2 threshold test and pair exclusions."""
    for sector, label, threshold in product(range(3), (False, True), (False, True)):
        label_test = (sector + 1 - label) % 3 == 0
        threshold_test = (sector + threshold) % 3 == 2
        assert label_test == (sector == 0 and label or sector == 2 and not label)
        assert threshold_test == (sector == 1 and threshold or sector == 2 and not threshold)
        available = sector != 2 and not label_test and not threshold_test
        assert available == (sector == 0 and not label or sector == 1 and not threshold)
        other_label_test = (sector + threshold) % 3 == 1
        assert (label_test and other_label_test) == (sector == 0 and label and threshold)


def field_palettes(positions, interior, border, x, y, z, fold):
    """Assign one label in each of the three fields on the same fold tokens."""
    first, *rest = interior
    sources = [first, *border]
    destinations = [*border, interior[-1]]
    free_tokens = [(0, sum(x[p] for p in sources))]
    source_pieces = partition(free_tokens, [x[p] for p in sources])
    destination_pieces = partition(free_tokens, [z[p] for p in destinations])

    def labels(tag, point, destination=None):
        row, column = point
        return ((tag, row), (tag, column), (tag, destination))

    trials = [(labels(INTERIOR, point), x[point]) for point in rest]
    trials.extend((labels(Y, point), y[point]) for point in positions)
    for source, supply in zip(sources, source_pieces):
        tag = FIRST if source == first else BORDER
        for destination, demand in zip(destinations, destination_pieces):
            count = size(intersection(supply, demand))
            if count:
                trials.append((labels(tag, source, destination), count))
    trials.append((labels(FILLER, (None, None)), fold - sum(x.values()) - sum(y.values())))

    fields = ({}, {}, {})
    observed_x, observed_y, observed_z = Counter(), Counter(), Counter()
    shifted_destination = dict(zip(rest, interior))
    end = 0
    for chosen, count in trials:
        assert count >= 0
        assert len({tag for tag, _ in chosen}) == 1
        (tag, row), (_, column), (_, destination) = chosen
        point = row, column
        if tag in X_TAGS:
            observed_x[point] += count
            if tag == INTERIOR:
                assert destination is None
                destination = shifted_destination[point]
            else:
                assert point == first if tag == FIRST else point in border
                assert destination in destinations
            observed_z[destination] += count
        elif tag == Y:
            observed_y[point] += count
        for field, label in zip(fields, chosen):
            palette = field.setdefault(label, [])
            if count:
                palette.append((end, end + count))
        end += count
    assert end == fold
    assert (observed_x, observed_y, observed_z) == (Counter(x), Counter(y), Counter(z))
    for field in fields:
        covered = sorted(interval for palette in field.values() for interval in palette)
        assert covered[0][0] == 0 and covered[-1][1] == fold
        assert all(end == start for (_, end), (start, _) in zip(covered, covered[1:]))
    return fields


def check_row(fields, boxes, fold, delta, expected):
    """Use the graph's allowed field labels to allocate the row vertex."""
    sector_zero = [(0, fold)]
    for field, indices in zip(fields, zip(*(axes for _, axes in boxes))):
        # A trial avoiding every excluded-label neighbor must select one of these.
        allowed = sorted(interval for (tag, index), palette in field.items()
                         if any(tag in tags and (axis is None or index in axis)
                                for (tags, _), axis in zip(boxes, indices))
                         for interval in palette)
        sector_zero = intersection(sector_zero, allowed)
    assert size(sector_zero) == expected == delta
    # Repeat the same trial list in all sectors and put u on its first delta tokens.
    # The spill tests leave exactly these sector-one tokens and no sector-two tokens.
    available = sector_zero + [(fold + delta, 2 * fold)]
    assert size(available) == fold


def check_block(q, fold, incoming, outgoing, reverse=False):
    m, c = 4 * q - 1, q * q
    delta = fold // 16
    a, remainder = divmod(delta, (2 * q - 1) ** 2 + 1)
    assert remainder == 0 and 0 < incoming <= outgoing <= a
    positions = list(product(range(m), repeat=2))
    interior = list(product(range(m - 1), range(m - 2)))
    if reverse:
        interior.reverse()
    border = sorted(set(positions) - set(interior))
    assert len(border) == 3 * m - 2

    x = dict.fromkeys(positions, a)
    for i, (r, s) in enumerate(interior):
        amount = c ** i * incoming
        t = m - 1 if i == len(interior) - 1 else m - 2
        x[r, s] -= amount
        x[m - 1, t] -= amount
        x[r, t] += amount
        x[m - 1, s] += amount
    z = {point: a + c * (value - a) for point, value in x.items()}
    orth = [{s for s in range(m) if ((r + 1) & (s + 1)).bit_count() % 2 == 0}
            for r in range(m)]

    def transform(array):
        left = {(r, s): sum(array[k, s] for k in orth[r]) for r, s in positions}
        return {(r, s): sum(left[r, k] for k in orth[s]) for r, s in positions}

    bx = transform(x)
    y = {point: delta - value for point, value in bx.items()}
    by = transform(y)
    for array in (x, y, z):
        assert min(array.values()) >= 0
        assert all(sum(array[r, s] for s in range(m)) == m * a for r in range(m))
        assert all(sum(array[r, s] for r in range(m)) == m * a for s in range(m))
    assert 0 < fold - 2 * m * m * a
    shift = dict(zip(interior, interior[1:]))
    assert all(z[destination] == x[source] for destination, source in shift.items())
    assert x[interior[0]] + incoming == z[interior[-1]] + outgoing == a

    fields = field_palettes(positions, interior, border, x, y, z, fold)

    def count(field, tags, index):
        return sum(size(fields[field].get((tag, index), [])) for tag in tags)

    for index in range(m):
        assert count(0, X_TAGS, index) == count(1, X_TAGS, index) == m * a
        assert count(0, (Y,), index) == m * a
    assert count(0, (FIRST,), interior[0][0]) + incoming == a
    assert count(2, FREE_TAGS, interior[-1]) + outgoing == a
    for point in positions:
        r, s = point
        orthogonal = (orth[r], orth[s], None)
        single = ({r}, {s}, None)
        if point in shift:
            source_r, source_s = shift[point]
            z_box = ((INTERIOR,), ({source_r}, {source_s}, None))
        else:
            z_box = (FREE_TAGS, (None, None, {point}))
        check_row(fields, ((X_TAGS, orthogonal), ((Y,), single)), fold, delta,
                  bx[point] + y[point])
        check_row(fields, (((Y,), orthogonal), z_box), fold, delta, by[point] + z[point])
    return 2 * m * m


def check(qs):
    """Return Q, the first tight scale M, and the number of row vertices checked."""
    assert qs and list(qs) == sorted(qs) and all(q >= 2 and (q & (q - 1)) == 0 for q in qs)
    denominators = [16 * ((2 * q - 1) ** 2 + 1) for q in qs]
    multipliers = [(q * q) ** ((4 * q - 2) * (4 * q - 3)) for q in qs]
    Q = denominators[-1] * prod(multipliers)
    fold = lcm(Q, *denominators)
    assert (fold == Q) == all(Q % denominator == 0 for denominator in denominators)
    counts = [fold // denominators[-1]]
    for multiplier in reversed(multipliers):
        previous, remainder = divmod(counts[-1], multiplier)
        assert previous > 0 and remainder == 0
        counts.append(previous)
    counts.reverse()
    assert counts[0] * Q == fold
    rows = sum(check_block(q, fold, counts[j], counts[j + 1], reverse=bool(j % 2))
               for j, q in enumerate(qs))
    return Q, fold, rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check_spills()
    for qs, ratio in [((2,), 1), ((4,), 1), ((8,), 1), ((2, 2, 4), 1),
                      ((2, 8), 5), ((2, 4, 8), 25)]:
        Q, M, rows = check(qs)
        assert M == ratio * Q
        print(f"q={qs}: {rows} rectangle vertices, M/Q={ratio}, Q has {Q.bit_length()} bits")
