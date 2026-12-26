"""Optional floating-point price search. Only upper26_prices.margin certifies a row."""
import sys
import time

import highspy
import numpy as np
from scipy.sparse import csr_matrix

from upper26_prices import (Box, MIX, Profile, SCALE, margin, mix_name, required, rules, terms)


def round_prices(p, sol):
    out = {k: int(round(SCALE*v)) for k, v in sol.items() if not k.startswith('@')}
    out['one'] = SCALE
    names = [mix_name(u, v) for u, v in MIX]
    out[max(names, key=out.get)] += SCALE-sum(out[k] for k in names)
    tri = sum((3*u+(p.m-3)*v)*out[mix_name(u, v)] for u, v in MIX)
    out['tri'] = max(out['tri'], (tri+4)//5+out['trilow']-out['trihigh'], *(out[f'close{i}'] for i in range(1, 4)))
    out['dd'] = min(out['dd'], SCALE-out['disc'])
    out['r'] = max(out['r'], 15*out['disc'])
    for a, b in [('left', 'right'), ('xlo', 'xhi'), ('dlo', 'dhi')]:
        delta = min(out[a], out[b])
        out[a] -= delta
        out[b] -= delta
    return {k: v for k, v in out.items() if v}


def update(h, matrix, limits):
    a = csr_matrix(matrix)
    h.addRows(a.shape[0], np.full(a.shape[0], -highspy.kHighsInf), np.array(limits, float),
              a.nnz, a.indptr, a.indices, a.data)


_cached = {}


def float_matrix(block):
    if block.name not in ('unit', 'special'):
        return block.values
    old = _cached.get(block.name)
    if old is None or old[0] is not block.values:
        old = block.values, block.values.astype(float)
        _cached[block.name] = old
    return old[1]


def search(p, box, bonus, history=None, show=False):
    sets = list(terms(p, box, bonus))
    fixed, free, limited, ruleset = rules(p)
    obj = {k: -v for k, v in required(p, box).items()}
    for a, t in sets:
        obj['@'+t.name] = a
    names = sorted(set(obj).union(*(set(t.keys) for _, t in sets), *(set(r) for r in ruleset)))
    ix = {k: i for i, k in enumerate(names)}
    n = len(ix)
    idx = [np.array([ix[k] for k in t.keys]) for _, t in sets]
    low = np.zeros(n)
    high = np.full(n, 100000.)
    for k in names:
        if k in fixed:
            high[ix[k]] = 0
        if k in limited:
            high[ix[k]] = 1
        if k in free:
            low[ix[k]] = -100000.
        if k.startswith('@'):
            low[ix[k]], high[ix[k]] = -1e8, 1e8
    low[ix['one']] = high[ix['one']] = 1
    solver = highspy.Highs()
    solver.setOptionValue('output_flag', False)
    solver.setOptionValue('threads', 1)
    solver.setOptionValue('presolve', 'off')
    solver.setOptionValue('solver', 'simplex')
    solver.addVars(n, low, high)
    solver.changeColsCost(n, np.arange(n, dtype=np.int32), np.array([obj.get(k, 0) for k in names]))
    update(solver, np.array([[r.get(k, 0) for k in names] for r in ruleset], float),
           np.zeros(len(ruleset)))
    order = []
    warm = {} if history is None else history
    def add(t, ids, select):
        if not len(select):
            return
        data = np.zeros((len(select), n))
        data[:, ids] = t.values[select]
        data[:, ix['@'+t.name]] = -1
        update(solver, data, -t.fixed[select])
        order.extend((t, int(j)) for j in select)
    for (_, t), ids in zip(sets, idx):
        if t.name == 'class':
            sel = np.arange(len(t.labels))
        else:
            sel = np.linspace(0, len(t.labels)-1, 18, dtype=int)
            if t.name in warm:
                indices = warm[t.name]
                sel = np.unique(np.concatenate((sel, indices[indices < len(t.labels)]))).astype(int)
        add(t, ids, sel)
    for it in range(100):
        solver.run()
        result = solver.getSolution()
        if solver.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            raise RuntimeError(solver.getModelStatus())
        v = np.array(result.col_value)
        before = len(order)
        for (_, t), ids in zip(sets, idx):
            if t.name == 'class':
                continue
            excess = float_matrix(t)@v[ids]+t.fixed-v[ix['@'+t.name]]
            q = min(8, np.count_nonzero(excess > 1e-5))
            if q:
                add(t, ids, np.argpartition(excess, -q)[-q:])
        if len(order) == before:
            break
    else:
        raise RuntimeError('No convergence')
    sol = dict(zip(names, v))
    primal = {}
    for (t, j), a in zip(order, result.row_dual[len(ruleset):]):
        if abs(a) > .00001:
            primal.setdefault(t.name, {})[j] = round(-float(a)/10, 3)
    if history is not None:
        history.update({k: np.array(sorted(a), int) for k, a in primal.items()})
    if show:
        print('solver', it, len(order), -solver.getObjectiveValue()/10)
        print('prices', {k: round(float(w), 3) for k, w in sol.items() if abs(w) > .001})
        for _, t in sets:
            if t.name in ('class', 'unit', 'special', 'pair', 'graph'):
                print(t.name, [(t.labels[j], v) for j, v in primal.get(t.name, {}).items()])
    prices = round_prices(p, sol)
    return margin(p, box, bonus, prices)/(10*SCALE), prices


if __name__ == '__main__':
    history = {}
    for arg in sys.argv[1:]:
        a = list(map(int, arg.split(',')))
        p = Profile(*a[:4])
        box = Box(*a[4:12])
        start = time.process_time()
        value, prices = search(p, box, a[12], history, show=len(a) > 13)
        print(arg, value, len(prices), round(time.process_time()-start, 3), flush=True)
