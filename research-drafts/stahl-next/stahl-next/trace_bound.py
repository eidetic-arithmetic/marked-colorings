"""Maximum size of a 2-intersecting family of four-subsets of eight."""
from itertools import combinations

def maximum():
    masks = [sum(1 << x for x in t) for t in combinations(range(8), 4)]
    edges = [sum(1 << j for j,b in enumerate(masks)
                 if 2 <= (a & b).bit_count() < 4) for a in masks]
    best = 1
    def visit(size, candidates):
        nonlocal best
        best = max(size, best)
        while size + candidates.bit_count() > best:
            bit = candidates & -candidates
            candidates ^= bit
            visit(size+1, candidates & edges[bit.bit_length()-1])
    visit(1, edges[0])
    return best

if __name__ == '__main__':
    print(maximum())
