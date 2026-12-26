"""Read both signs of a mark using cells selected by permutation words."""

from itertools import product
from random import Random


def test(seed, batches, slots, d, prime=5, columns=4):
    rng = Random(seed)
    base = (batches + slots + 2)*prime*(1 << d)
    mid = base + 1
    cell = mid + prime
    D = (1 << d) - 1
    mask = (1 << (prime*D)) - 1
    Q = cell + 2*batches*slots*D*prime
    whole = (1 << Q) - 1
    styles = list(product(range(batches), range(slots)))

    def region(g, i, side):
        return cell + (2*(g*slots + i) + side)*prime*D

    # Close spacing of adjacent words tests crossings of slot boundaries.
    word = max(1, d+1)
    target = {(g, i, j): rng.randrange(D+1)
              for g, i in styles for j in range(columns)}
    count = 0
    for j in range(columns):
        stream = sum(target[g, i, j] << (d*(g*slots+i)) for g, i in styles)
        tags = [(stream >> q) & ((1 << word)-1)
                for q in range(0, d*batches*slots, word)]
        order = rng.sample(range(len(tags)), len(tags))
        shifts = [rng.randrange(1 << word) for _ in tags]
        receiver = [None]*len(tags)
        for q, v in enumerate(order):
            receiver[v] = shifts[q] ^ tags[q]
        positive = [(1 << (base-(batches+slots-1)*prime*D))-1]*batches
        negative = [((1 << base)-1) | (((1 << prime)-1) << mid)]*batches
        for g, i in styles:
            for k in range(d):
                q, offset = divmod((g*slots+i)*d+k, word)
                bit = ((receiver[order[q]] ^ shifts[q]) >> offset) & 1
                width = prime << k
                chunk = ((1 << width)-1) << (width-prime)
                positive[g] |= chunk << region(g, i, bit)
                if bit:
                    negative[g] |= chunk << region(g, i, 0)
        for g, i in styles:
            for b in range(prime):
                row = sum(mask << region(u, i, 0) for u in range(batches))
                row |= ((1 << b)-1) << mid
                y = base + b + prime*target[g, i, j]
                assert (row | positive[g]).bit_count() == y
                row |= (1 << mid)-1
                assert ((whole ^ row) | (whole ^ negative[g])).bit_count() == Q-y
                count += 2
    return count


if __name__ == "__main__":
    print("Mark readings:", sum(test(900+b, b, s, d)
                                for b, s, d in product(range(1, 6), repeat=3)))
