"""Integer pricing identities for Upper-Layers.md, shared with the optional search."""

from dataclasses import dataclass
from functools import cache, lru_cache
from itertools import combinations, product
from math import comb as C

import numpy as np

from check28 import possibilities, unforced
from deletion_prices import counts
from five import caps
from pair_overlap import discount
from thirtyfive import ODD, majority
from thirtysix import labelled
from thirtytwo import OFFSET, traces
from triangle_prices import fifth10
from upper_layers import alternatives, credit, groups, incident, off_unhit

ORDER = 27
SCALE = 10**6
MIX = tuple(product(range(35, 126, 10), (0, 10, 17)))
HI = tuple(range(13, 22))
LO = tuple(product((5, 6, 7, 8), (0, 1, 2), (0, 1)))
TAIL = (2, 4, 6, 8, 10, 12)


@dataclass(frozen=True)
class Profile:
    """The second case has a split (six), some marked HM (seven) or five or more (eight)."""
    z: int
    second: int
    trace: int

    @property
    def m(self):
        return ORDER-self.z

    @property
    def b(self):
        return ORDER-9+self.z

    @property
    def hm(self):
        return {6: 13, 7: 13+2*self.second, 8: 16}[self.z]

    @property
    def special(self):
        return 2-self.second if self.z == 6 else self.z-4


@dataclass(frozen=True)
class Box:
    """Intervals for edges, degree excess at four, deficit at two."""
    lo: int
    hi: int
    x: int
    y: int
    d: int
    f: int


def pos(a):
    return max(0, a)


def lower_name(j, w, l):
    return f'lt{j}{w}{l}'


def mix_name(u, v):
    return f'm{u}_{v}'


def features(z, c, same, s, second):
    """Variable part of the unit rebate, before taking maxima."""
    a, b, d, f = c
    r = a+2*b+3*d+4*f
    limit = 4+same+int(z == 6 and second)
    row = dict(p1=a, p2=b, p3=d, p4=f, levy=-s, odd=-(s % 2),
               singleton=-pos(a-limit), nonhm=-pos(a-8), dup=same)
    for j in HI:
        row[f"up{j}"] = (z-1)*pos(2*r-j)
    for i in range(1, 4):
        row[f'pos{i}'] = -pos(s-i*a-b)
        row[f'neg{i}'] = -pos(i*a-s)
    for j in TAIL:
        row[f'su{j}'] = (z-1)*pos(s-j)
        row[f'sl{j}'] = (z-1)*pos(j-s)
        row[f'sb{j}'] = (z-1)*pos(j-s)
    for j, w, l in LO:
        row[lower_name(j, w, l)] = (z-1)*pos(2*(j-a-w*(2*b+3*d)-8*f)-l*s)
    return row


def collection(p):
    """Name and permitted weight of the designated centers."""
    z = p.z
    extra = []
    if z == 6:
        extra = [('part', 2), ('half', 1)]
    if z == 7:
        extra = [('part', 4 if p.second else 3)]
    return [('ord', 0), ('all', z)] + extra


def reductions(p, kind, t, k, role):
    if role is None:
        return {}
    ordinary = (kind == 'ordinary' and (t, k) != (1, 1)) or (kind == 'triangle' and k < 3)
    four = kind == 'marked' and t >= 4
    row = {f'all{role}': -1}
    if ordinary:
        row[f'ord{role}'] = -1
    if p.z == 6:
        if ordinary or four:
            row[f'part{role}'] = -1
            row[f'half{role}'] = -(2 if ordinary or p.second else 1)
    if p.z == 7 and (ordinary or four and (p.second or not k)):
        row[f'part{role}'] = -1
    return row


def triangle_terms(kind, t, k, e):
    """Linear pieces of the closing price in thirtyone.py."""
    if not e:
        return [{}]
    if t == 5:
        if k not in (1, 2, 3):
            return [{}]
        count = 3 if k == 1 else C(e, 2)
        return [{'tri': count, f'close{k}': -count}]
    tri = kind == 'triangle'
    count = int(e == 3) if tri else C(e, 2)
    return [{'tri': count, f'close{h}': e*(1 if t == 4 else 4)}
            for h in (1, 2, 3) if k <= h and t-k-int(tri) <= 4-h] or [{'tri': count}]


def bills(p, bonus):
    """All possible class bills, with one price for a unit of unforced capacity."""
    z, cl = p.z, p.trace
    side = z == 6 and p.second
    allow = 4 if z == 6 or (z == 7 and not p.second) else 5
    for item in labelled(ORDER, z, caps(ORDER), allow):
        kind, t, k, f, rest, _, hm, pure, e, g, size = item
        marked, star, tri = kind == 'marked', kind == 'ordinary', kind == 'triangle'
        if marked and (t == 1 and not k or z == 6 and t == 4 and k not in (1, 2)):
            continue
        if z == 8 and p.second and marked and t > k >= 3:
            continue
        a, b, c, d = traces(kind, t, k)
        base = dict(one=f[1], y3=f[3], y4=f[4], y5=f[5], edge=e, left=e, right=-e,
                    levy=e*g, odd=g*(e % 2), hm=-int(hm), pure=-int(pure))
        if z >= 7 and (not t or (marked or tri) and t == k):
            base["block"] = 1
        if marked and hm:
            base.update(marked=-1)
        if g:
            base[f'p{size}'] = -g
        if z == 6 and marked and t == 4:
            base[f'special{size}'] = -1
        if star and e >= 2:
            base[f'center{e}'] = -1
        base['capacity'] = 2*e if tri else e*(not hm)+int(e == 1)
        multiples = C(z, 2)-C(z-k, 2)
        if e:
            nu = 2 if tri and e == 3 else C(e, 2)
            base['one'] -= bonus*(z-g)*(2*e-nu)
        if star:
            q, r = 0, multiples
        elif marked:
            q, r = k, (z-1-k)*(t-k)
        else:
            q, r = C(k, 2), (multiples-C(k, 2))*(t-k)
        base.update(q=q, r=r, other=e*C(z-k, 2), oddp=multiples*(e % 2),
                    disc=-discount(z, kind, t, k))
        if size == 1 and g:
            if not (star and hm):
                base['singleton'] = base['nonhm'] = g
            for i in (1, 2, 3):
                base[f'pos{i}'] = g*pos(e-i)
                base[f'neg{i}'] = g*pos(i-e)
        if star:
            for j in TAIL:
                base[f'sl{j}'] = C(k, 2)*e
        if marked or tri:
            for j, w, l in LO:
                loss = 2*int(k == 2) if tri else k*(t-k)*(1 if t-k == 1 else w)
                base[lower_name(j, w, l)] = 2*loss
        labels = [{}]
        if star and hm:
            labels = [{f'clique{j}': -majority(z, k, j) for j in ODD}]
            if pure:
                labels[0]['mate'] = 1
                second = dict(mate=-1, copies=-1)
                if z == 6:
                    if not side:
                        second['dup'] = -5
                    else:
                        second['exists'] = 1
                else:
                    second['singleton'] = 5
                labels.append(second)
        for missing in range(1+int(d)):
            inactive, quad = a or missing, d and not missing
            if quad and cl == 2:
                continue
            case = dict(inactive=-int(inactive or cl <= 1 and (c or quad) or cl == 0 and b),
                        short=-int(c), quad=-int(inactive or quad),
                        path=-int(inactive)*(4 if z == 6 else 4*z//3)-int(star and t == 5 and k == 3))
            for role, level in possibilities(kind, t, k, 0, 0, quad):
                cap = rest
                if level >= 3:
                    cap = min(cap, unforced(ORDER, t, level))
                for label, wedge in product(labels, triangle_terms(kind, t, k, e)):
                    row = {**base, **case, **label, **wedge, **reductions(p, kind, t, k, role)}
                    row['one'] += cap
                    yield (kind, t, k, level, missing), row


def packs(j, t=5):
    if t == 1:
        yield {}
        return
    for v in range(j//t+1):
        for a in packs(j-t*v, t-1):
            yield {**a, f'center{t}': 10*v}


@cache
def rosters(p):
    """Caps tied to the same distribution of copies across marked HM blocks."""
    z, side = p.z, p.second
    limits = {7: (13, 14, 15), 8: (12, 14, 15, 16)}
    rows = set()
    for k in range(z-4):
        # A tuple is one block of centers. Distinct blocks avoid each other's
        # centers, and two singleton blocks cannot have the same five leaves.
        shapes = [()] if not k else [(k,)]
        if z == 8 and k >= 2:
            shapes.append((k-1, 1))
        for shape, mult in product(shapes, product(range(1, 4), repeat=k)):
            if mult.count(3) > 1:
                continue
            h = sum(mult)
            if (h > 0 if z == 7 else h >= 5) != bool(side):
                continue
            groups, offset = [], 0
            for j in shape:
                groups.append(mult[offset:offset+j])
                offset += j
            if any(sum(pair) > 3 for g in groups for pair in combinations(g, 2)):
                continue
            pairs = [a for g in groups for a in g for _ in range(6-len(g))]
            pairs += [a+b for g in groups for a, b in combinations(g, 2)]
            assert sum(pairs) == 5*h
            q2 = sum(pos(a-1) for a in pairs)
            q3 = pairs.count(3)
            needed = 0 if not k else 6 if len(shape) == 1 else 6+max(map(sum, groups))
            copies, pure = 4, 8
            if max(mult, default=0) >= 2:
                copies, pure = 3, 6
            if len(shape) == 2 and k == 3:
                copies = 1
            if sum(a >= 2 for a in mult) >= 2:
                copies, pure = 0, 1
            rows.add((limits[z][k], h, q2, q3, needed, copies, pure))
    return support('roster', [(a, dict(hm=a[0], marked=a[1], two=-a[2], three=-a[3],
                                      block=-a[4], copies=a[5], pure=a[6]))
                              for a in sorted(rows)])


@cache
def graph(m):
    """Negative of the tenfold degree minimum, including arbitrary star packs."""
    rows = []
    for j in range(m):
        x, d = pos(j-4), pos(2-j)
        r = {mix_name(u, v): -fifth10(m, j, u, v) for u, v in MIX}
        r.update(edge=-5*j, xlo=10*x, xhi=-10*x, dlo=10*d, dhi=-10*d)
        for a in packs(j):
            outgoing = sum(i*a[f'center{i}'] for i in range(2, 6))
            rows.append((j, {**r, **a, 'capacity': -pos(10*x-outgoing)}))
    return rows


def required(p, box):
    """The linear terms in ten times the lower bill, before support functions."""
    z, m, cl = p.z, p.m, p.trace
    slack = 2*z-1
    demand = {f'y{j}': (1+j)*C(z, j)*C(m, 5-j) for j in (3, 4, 5)}
    demand.update(one=2*z*C(m, 4), path=-slack*(4 if z == 6 else 4*z//3),
                  inactive=-(slack-OFFSET[cl]), short=-3, quad=-(slack-4),
                  left=box.lo, right=-box.hi, xlo=box.x, xhi=-box.y,
                  dlo=box.d, dhi=-box.f)
    if z == 6:
        demand.update(hm=-13, pure=-5, copies=-1)
        if p.second:
            demand['exists'] = 1
    for j in ODD:
        demand[f'clique{j}'] = -4*C(z, j)
    return {k: 10*v for k, v in demand.items()}


def rules(p):
    """Variable bounds and the constraints linking triangle and discount prices."""
    fixed = set()
    if p.z == 6:
        fixed.update(('two', 'three'))
    if p.trace != 2:
        fixed.add('short')
    if p.trace != 3:
        fixed.add('quad')
    if p.trace == 5:
        fixed.add('inactive')
    free = {'edge', 'levy', 'q', 'other', 'p1', 'p2', 'p3', 'p4'}
    free.update(f'center{i}' for i in (2, 3, 4, 5))
    limited = {'disc', 'y3', 'y4', 'y5'}
    rows = [{'disc': 15, 'r': -1}] + [{f'close{j}': 1, 'tri': -1} for j in (1, 2, 3)]
    mix = {mix_name(u, v): 1 for u, v in MIX}
    rows.extend([{**mix, 'one': -1}, {**{k: -1 for k in mix}, 'one': 1},
                 {**{mix_name(u, v): 3*u+(p.m-3)*v for u, v in MIX}, 'tri': -5}])
    return fixed, free, limited, rows


@dataclass
class Support:
    """Rows of linear forms with separate integer constants."""
    name: str
    keys: tuple
    values: np.ndarray
    fixed: np.ndarray
    labels: tuple

    def maximum(self, prices):
        selected = np.array([prices.get(k, 0) for k in self.keys], dtype=np.int64)
        assert int(np.abs(self.values).max(initial=0))*sum(abs(int(x)) for x in selected) < 2**61
        assert int(np.abs(self.fixed).max(initial=0))*SCALE < 2**61
        return int((self.values @ selected + SCALE*self.fixed).max())


def support(name, rows):
    labels, records = zip(*rows)
    keys = tuple(sorted(set.union(*(set(r) for r in records))-{'one'}))
    values = np.array([[r.get(k, 0) for k in keys] for r in records], dtype=np.int64)
    return Support(name, keys, values, np.array([r.get('one', 0) for r in records]), labels)


@cache
def ordinary_graph(m):
    return support('graph', graph(m))


@cache
def budgets(z, second):
    p = Profile(z, second, 0)
    out = []
    for prefix, k in collection(p):
        multiplier = 2 if prefix == 'half' else 1
        choices = counts(ORDER, k, p.b, min(p.hm, ORDER-13+k))
        group = support(prefix, [(v, {f'{prefix}{i}': multiplier*a for i, a in enumerate(v)})
                                 for v in choices])
        out.append(group)
    return out


@cache
def units(z, second):
    m = ORDER-z
    cases = []
    bounds, start = [], []
    slots = {}
    for c in groups(m):
        if z == 6 and c[3]:
            continue
        for same in range(1+int(z == 6 and not second and c[0] >= 2)):
            opts = alternatives(m, c, same)
            if not opts:
                continue
            for s in range(1+4*c[0]+c[1]):
                start.append(len(bounds))
                for u, v, a, w, l in opts:
                    tag = (u, v, s, l) if l else (0, 0, 0, 0)
                    i = slots.setdefault(tag, len(slots))
                    bounds.append((u, s, a, w, i))
                cases.append((c, same, s))
    return tuple(cases), np.array(bounds, np.int64).T.copy(), np.array(start), tuple(slots)


@lru_cache(8)
def rates(z, second, lo, bonus):
    """The exposure term is nondecreasing in e. Evaluate at its lower endpoint."""
    rows = units(z, second)[3]
    table = np.zeros((len(rows), 2*lo+1), np.int64)
    for i, (u, v, s, l) in enumerate(rows):
        if lo <= s or not l:
            continue
        e = lo-s
        table[i, :2*e+1] = incident(u, v, e, l, bonus)
    return table


@lru_cache(48)
def off_table(z, lo):
    m = ORDER-z
    table = np.zeros((m+1, 5, lo+1, 2*lo+1), np.int64)
    for u in range(6, m+1):
        for h in range(min(4, m-u)+1):
            for e in range(lo+1):
                table[u, h, e, :2*e+1] = off_unhit(m, u, m-u-h, e)
    return table


@cache
def payments(z, second):
    from laminar import L
    m = ORDER-z
    cases, (_, s, _, _, _), start, _ = units(z, second)
    lengths = np.diff(start, append=len(s))
    totals = [sum(j*t for j, t in enumerate(c, 1)) for c, _, _ in cases]
    values = [sum(t*L(m+1, j) for j, t in enumerate(c, 1))-2*C(m, 4) for c, _, _ in cases]
    return np.repeat(totals, lengths), np.repeat(values, lengths)


@lru_cache(48)
def rebates(z, second, lo, hi, y, f, bonus):
    # Integer equivalent of upper_layers.unit on feasible s <= hi.
    # Values at unused trial counts outside that range can differ.
    (u, s, a, w, index), start = units(z, second)[1:3]
    e = np.maximum(0, lo-s)
    exposed = np.maximum(2*(ORDER-z-u)-f-2*s, 2*e-4*u-y)
    xi = np.minimum(2*e, np.maximum(0, exposed))
    base = a+np.minimum(e*(w-2*bonus), np.maximum(0, hi-s)*(w-2*bonus))
    base += rates(z, second, lo, bonus)[index, xi]
    if not bonus and lo <= 65:
        r, pay = payments(z, second)
        h = r-(ORDER-z-u)
        x2 = np.maximum(0, np.maximum(exposed-2*(hi-lo), 2*e-4*u-y))
        best = pay+off_table(z, lo)[u, h, e, np.minimum(2*e, x2)]
        base = np.maximum(base, best)
    return -np.minimum.reduceat(base, start)


@lru_cache(16)
def unit_rows(z, second, special):
    cases = units(z, second)[0]
    selected, items = [], []
    for i, (c, same, s) in enumerate(cases):
        if c[3] and not special:
            continue
        row = features(z, c, same, s, second)
        if special and z == 6:
            row.update(special2=c[1], special3=c[2])
        selected.append(i)
        items.append(((c, same, s), row))
    return np.array(selected), support('special' if special else 'unit', items)


@lru_cache(24)
def paired(m, y, limit):
    rows = []
    for q, r, e in product(range(4), range(m+1), range(limit+1)):
        need, disc = credit(m, q, r, e, y)
        rows.append((q, r, e, need, disc))
    return np.array(rows, np.int64).T.copy()


@lru_cache(24)
def pair_rows(m, lo, hi, y):
    """Negative pair prices. Keep e on the r=m truncation bin."""
    q, r, e, need, disc = paired(m, y, min(5*(2*ORDER-m-9), 10*((hi+9)//10)))
    keep = ((e+4*r >= lo) | (r == m)) & (e <= hi)
    q, r, e, need, disc = [v[keep] for v in (q, r, e, need, disc)]
    small, large = np.maximum(0, lo-e), hi-e
    row = dict(q=-q, r=-r, other=-e, disc=disc, two=np.maximum(0, q-1),
               three=np.maximum(0, q-2), oddp=-(small % 2)*int(lo == hi))
    for j in HI:
        row[f'up{j}'] = -2*np.maximum(0, r-j)
    for j in TAIL:
        row[f'su{j}'] = -np.maximum(0, small-2*j)
        row[f'sl{j}'] = -np.maximum(0, 2*j-large)
        row[f'sb{j}'] = -2*np.maximum(0, j-large)
    for j, w, l in LO:
        row[lower_name(j, w, l)] = -2*np.maximum(0, 2*(j-r)-l*large)
    labels = tuple(zip(q, r, e))
    return Support('pair', tuple(row), np.stack(list(row.values()), axis=1), -need, labels)


def terms(p, box, bonus):
    """Terms subtracted from the tenfold lower bound, with multiplicity."""
    z, side = p.z, p.second
    yield 10*p.b, support('class', bills(p, bonus))
    yield p.m, ordinary_graph(p.m)
    if z >= 7:
        yield 10, rosters(p)
    for tests in budgets(z, side):
        yield 10, tests
    yield 10*C(z, 2), pair_rows(p.m, box.lo, box.hi, box.y)
    amounts = rebates(z, side, box.lo, box.hi, box.y, box.f, bonus)
    for special, number in ((False, z-p.special), (True, p.special)):
        ix, block = unit_rows(z, side, special)
        yield 10*number, Support(block.name, block.keys, block.values, amounts[ix], block.labels)


def dot(prices, coeff):
    return sum(prices.get(k, 0)*v for k, v in coeff.items())


def margin(p, box, bonus, prices):
    assert 0 <= bonus <= 20 and prices.get('one') == SCALE
    fixed, free, limited, conditions = rules(p)
    for k, v in prices.items():
        assert type(v) is int and abs(v) <= 10**12
        assert (not v or k not in fixed) and (v >= 0 or k in free)
        assert v <= SCALE or k not in limited
    assert all(dot(prices, r) <= 0 for r in conditions)
    return dot(prices, required(p, box))-sum(
        count*t.maximum(prices) for count, t in terms(p, box, bonus))
