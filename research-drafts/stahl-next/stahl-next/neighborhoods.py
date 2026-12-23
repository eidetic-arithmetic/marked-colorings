"""Check both local palette obstructions from neighborhoods.md.
The star symbol (None) in a domain denotes every not-yet-named color.
"""
from itertools import combinations


def check(k,split):
    ground = set(range(2*k+int(not split)))
    sets = list(map(set, combinations(sorted(ground), k)))
    N = len(sets)
    balls = [[j for j,T in enumerate(sets) if len(S-T)<=1] for S in sets]
    opposite = [[j for j,T in enumerate(sets) if S.isdisjoint(T)] for S in sets]
    six = [set(u) for u in combinations(ground,k+1)]
    sub = [[i for i,T in enumerate(sets) if T<=S] for S in six]
    far = [[j for j,T in enumerate(six) if len(S&T)==2] for S in six]
    calls = 0

    def visit(dom, used):
        nonlocal calls
        calls += 1
        changed = True
        while changed:
            changed = False
            for i,B in enumerate(balls):
                if not dom[i]:
                    return False
                if len(dom[i]) == 1 and None not in dom[i]:
                    for j in opposite[i]:
                        if dom[j] & dom[i]:
                            dom[j] = dom[j] - dom[i]
                            changed = True
                forced = set()
                for j in B:
                    if len(dom[j]) == 1 and None not in dom[j]:
                        forced.update(dom[j])
                if len(forced)>2:
                    return False
                if len(forced)==2:
                    for j in B:
                        if not dom[j] <= forced:
                            dom[j] = dom[j] & forced
                            changed = True

            if not split:
                continue
            pals = [frozenset().union(*(dom[j] for j in B if len(dom[j])==1 and None not in dom[j])) for B in sub]
            for i,P in enumerate(pals):
                if len(P)==2:
                    for a in far[i]:
                        if P == pals[a]:return False
                        if len(pals[a])==1 and pals[a]<=P:
                            forbidden=P-pals[a]
                            for j in sub[a]:
                                if forbidden & dom[j]:
                                    dom[j]=dom[j]-forbidden
                                    changed=True
        # Approximate the number of unnamed choices for ordering only.
        sizes = [len(D)+(10-used if None in D else 0) for D in dom]
        active = [i for i,D in enumerate(dom) if len(D)>1 or None in D]
        if not active:
            return True
        def score(i):
            return sum(-1 if sizes[j]==1 else sizes[j] for j in balls[i])-100*sizes[i]
        i = max(active, key=score)
        for c in dom[i]:
            nxt = dom.copy()
            if c is None:
                nxt = [D | {used} if None in D else D for D in dom]
                nxt[i] = {used}
                if visit(nxt,used+1):
                    return True
            else:
                nxt[i] = {c}
                if visit(nxt,used):
                    return True
        return False

    X = set(range(k+1))
    for r in range(1,(k+1)//2+1):
        dom = [{0,1,None} if split else {0,1,2,None} for _ in sets]
        for i,S in enumerate(sets):
            if S <= X:
                dom[i] = {int(next(iter(X-S)) >= r)}
            if not split and S == ground-X:
                dom[i] = {2}
        assert not visit(dom,2 if split else 3)
    print('rank',k,'vertices',N,'search nodes',calls,flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for k in range(2,6):
        check(k,False)
    check(5,True)
