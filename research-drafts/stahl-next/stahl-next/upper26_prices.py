"""Common bills for all surviving profiles at 26. See Upper-26.md."""

from dataclasses import dataclass
from functools import cache, lru_cache
from itertools import combinations, product
from math import comb as C

import numpy as np

from check28 import possibilities, unforced
from five import caps
from thirtyfive import ODD, majority
from thirtysix import labelled
from thirtytwo import OFFSET, traces
from triangle_prices import fifth10
from upper_layers import groups, hit, tri
from upper_prices import (HI, LO, SCALE, TAIL, Support, dot, lower_name, mix_name,
                          pos, support)
from upper26_deletion import counts
from upper26_layers import alternatives, incident, off_unhit, pair_credit

ORDER = 26
MIX = tuple(product(range(6, 84, 3), (0, 4, 8, 11, 14, 17)))


@dataclass(frozen=True)
class Profile:
    """z marks, d doubles. At six units the modes distinguish pure copies and HM centers."""
    z: int
    d: int
    mode: int
    trace: int

    @property
    def m(self):
        return ORDER-self.z

    @property
    def b(self):
        return ORDER-9+self.z+self.d

    @property
    def y(self):
        return self.z-self.d

    @property
    def six(self):
        return self.z == 6 and not self.d

    @property
    def hm(self):
        if self.d:
            return ORDER-13+self.z-5
        return {6: 12+int(self.mode == 3), 7: 12+2*self.mode, 8: 15, 9: 16, 10: 18}[self.z]

    @property
    def special(self):
        return (2, 2, 1, 0)[self.mode] if self.six else self.z-4

    @property
    def selected(self):
        return (0, 1, 2, 0)[self.mode] if self.six else 0


@dataclass(frozen=True)
class Box:
    """Intervals for edges, excess at four, deficit at two, triangles."""
    lo: int
    hi: int
    x: int
    y: int
    d: int
    f: int
    tmin: int
    tmax: int


def collection(p):
    extra = []
    if p.z == 6:
        extra = [('part', 1 if p.six and p.mode == 2 else 2), ('half', 1)]
    if p.z == 7 and not p.d:
        extra = [('part', 4 if p.mode else 3)]
    return [('ord', 0), ('all', p.z+p.d)]+extra


def reductions(p, kind, t, k, role):
    if role is None:
        return {}
    ordinary = (kind == 'ordinary' and (t, k) != (1, 1)) or (kind == 'triangle' and k < 3)
    four = kind == 'marked' and t >= 4
    row = {f'all{role}': -1}
    if ordinary:
        row[f'ord{role}'] = -1
    if p.z == 6 and (ordinary or four):
        row[f'part{role}'] = -1
        row[f'half{role}'] = -(2 if ordinary or p.six and p.mode == 2 else 1)
    if p.z == 7 and not p.d and (ordinary or four and (p.mode or not k)):
        row[f'part{role}'] = -1
    return row


def triangle_terms(p, kind, t, k, e, level):
    """All linear pieces for ordinary triangles. The second entry caps unforced payments."""
    if not e:
        return [({}, 10**5)]
    if t == 5:
        if k not in (1, 2, 3):
            return [({}, 10**5)]
        count = 3 if k == 1 and not p.d else C(e, 2)
        return [({'tri': count, f'close{k}': -count}, 10**5)]
    triangle = kind == 'triangle'
    count = int(e == 3) if triangle else C(e, 2)
    result = [({'tri': count}, 10**5)]
    repeats = 1 if t == 4 else min(4, level) if not triangle and t >= 2 else 4
    for h in (1, 2, 3):
        if k > h or t-k-int(triangle) > 4-h:
            continue
        for j in range(1, repeats+1):
            own = 0 if not p.d and not triangle and (t, k) == (3, 0) else count
            cap = 10**5
            if not triangle and t == 3 and j >= 3:
                cap = (140 if j == 3 else 16)+(3 if level == 3 else 78)
                if level == 4:
                    wasted = C(p.m-4, 2)-C(p.m-4-j, 2) if not k else 0
                    cap = max(cap, 231-wasted)
            row = {'tri': own, f'close{h}': j*e}
            if not triangle and e >= 2:
                row.update({f'center{e}': 0, f'center{e+j}': -1})
            result.append((row, cap))
    return result


def classes(p):
    """Attach the possible positions of a double to each ordinary class description."""
    z = p.z
    no_hm = p.six and p.mode != 3 or z == 7 and not p.d and not p.mode
    for item in labelled(ORDER, z, caps(ORDER), 4 if no_hm else 5):
        kind, t, k, _, _, _, _, pure, _, _, _ = item
        marked = kind == 'marked'
        if marked and t == 1 and not k:
            continue  # a lone crossing pair is recorded at its ordinary end
        if p.six:
            if marked and t == 4 and (k in (0, 3) or k == 4 and no_hm):
                continue
            if p.mode == 3 and (pure or marked and 0 < k < t or kind == 'triangle' and k == 2):
                continue
        if z == 8 and not p.d and p.mode and marked and t > k >= 3:
            continue
        # j unit leaves (vertices for triangles). A marked star center may be the double.
        for j in range(k-min(p.d, k), k+1):
            if j+marked <= p.y:
                yield item, j, False
        if p.d and marked and t <= 3:
            yield item, k, True


def options(p, kind, t, k, role, level, cap):
    """Allowance, deletion assignments and hard-class indicator."""
    if not t:
        return [(3814, {'all2': -1}, 0), (3664, {'all3': -1}, 0), (3320, {}, 1)]
    terms = reductions(p, kind, t, k, role)
    if kind == 'triangle':
        return [(cap, {**terms, 'all6': -1}, 1)]
    if t == 1 and level == 3:
        return [(cap, {'all2': -1}, 0), (2198, {'all3': -1}, 0), (1961, {}, 1)]
    if 2 <= t <= 3 and level == 4:
        soft = dict(terms)
        del soft[f'all{7-t}']
        soft['all3'] = -1
        return [(cap, soft, 0), (min(cap, 231) if t == 3 else cap, terms, 1)]
    return [(cap, terms, 0)]


def bills(p, bonus):
    """Linear forms for one class. In the unit formulas a double is omitted."""
    m, z, y, cl = p.m, p.z, p.y, p.trace
    for item, j, center in classes(p):
        kind, t, k, f, rest, _, hm, pure, e, _, size = item
        marked, star, triangle = kind == 'marked', kind == 'ordinary', kind == 'triangle'
        u = t-k
        a, b, c, d = traces(kind, t, k)
        mu = C(y, 2)-C(y-j, 2)
        # q fixed pairs, g group occurrences at units, gr occurrences at unit pairs.
        if center:
            q = g = gr = 0
        elif star:
            q, g, gr = 0, j, mu
        elif marked:
            q, g, gr = j, int(u > 0), (y-1-j)*int(u > 0)
        else:
            q, g, gr = C(j, 2), j*int(u > 0), (mu-C(j, 2))*int(u > 0)
        r = size*gr
        plus = C(y-j, 2) if e else 0
        one = g*(C(m, 4)-C(m-size, 4))
        if e:
            one += (y-g)*(tri(m, u) if triangle else hit(m, e))
        nu = 2*int(e == 3) if triangle else C(e, 2)
        two = q*C(m, 3)+gr*(C(m, 3)-C(m-size, 3))+plus*((m-2)*e-nu)
        assert one <= f[1] and two <= f[2]
        base = dict(one=one, y3=f[3], y4=f[4], y5=f[5], edge=e, left=e, right=-e,
                    levy=e*g, odd=g*(e % 2), hm=-int(hm), pure=-int(pure))
        if p.d:
            base.update(double1=f[1]-one, double2=f[2]-two)
        else:
            assert one == f[1] and two == f[2]
        if marked and hm:
            base['marked'] = -1
        if g:
            base[f'p{size}'] = -g
        if star and e >= 2:
            base[f'center{e}'] = -1
        base['capacity'] = 2*e if triangle else e*(not hm)+int(e == 1)
        base['one'] -= bonus*(y-g)*(2*e-nu)
        delta = plus*(2*e-nu)
        base.update(q=q, r=r, other=e*plus, oddp=mu*(e % 2), disc=delta-10*gr*C(size, 2),
                    dd=3*plus if star and e >= 2 else delta)
        if size == 1 and g:
            for i in range(1, 5):
                base[f'epa{i}'] = g*(pos(e-i) if star and hm else e)
                base[f'epb{i}'] = 0 if star and hm and not pure else g*pos(i-e)
            if not (star and hm):
                base['singleton'] = g
            for i in range(1, 4):
                base[f'pos{i}'] = g*pos(e-i)
                base[f'neg{i}'] = g*pos(i-e)
        if star:
            for i in TAIL:
                base[f'sl{i}'] = C(j, 2)*e
        if not center and (marked or triangle):
            for i, w, l in LO:
                loss = 2*int(j == 2 and u == 1) if triangle else j*u*(1 if u == 1 else w)
                base[lower_name(i, w, l)] = 2*loss
        if z == 6 and marked and t == 4 and u:
            base[f'special{u}'] = -1
        if not p.d and (z in (7, 8) or p.six and p.mode == 3):
            if not t or marked and t == k or triangle and k == 3:
                base['block'] = 1
        labels = [{}]
        if star and hm:
            labels = [{f'clique{i}': -majority(z, k, i) for i in ODD}]
            if p.d:
                labels[0]['through'] = j-k
            if p.six and not pure and k >= 2:
                labels[0]['intersect'] = -k
            if pure:
                labels[0]['mate'] = 1
                if p.six:
                    labels[0]['intersect'] = -6
                    base['total'] = 1
                labels.append(dict(mate=-1, copies=-1, singleton=g, repeat=1))
        for missing in range(1+int(d)):
            inactive, quad = a or missing, d and not missing
            if quad and cl == 2:
                continue
            case = dict(inactive=-int(inactive or cl <= 1 and (c or quad) or cl == 0 and b),
                        short=-int(c), quad=-int(inactive or quad),
                        path=-int(inactive)*(4 if z == 6 else 4*z//3)-int(star and t == 5 and k == 3))
            for role, level in possibilities(kind, t, k, 0, p.d, quad):
                cap = min(rest, unforced(ORDER, t, level)) if level >= 3 else rest
                for label, (wedge, wcap) in product(labels, triangle_terms(p, kind, t, k, e, level)):
                    core = {**base, **case, **label, **wedge}
                    for cost, terms, hard in options(p, kind, t, k, role, level, cap):
                        row = {**core, **terms, 'small': hard}
                        row['one'] += min(cost, wcap)
                        for ri, ai in SAMPLES:
                            row[f'core{ri}_{ai}'] = corecost(m, kind, t, k, level, cost, ri, ai)
                        yield (kind, t, k, level, missing, hard, j, center), row


SAMPLES = [(r, a) for r, vals in ((7, (1,)), (8, (2, 3, 4)), (9, (4, 5, 6, 7, 8)),
                                  (10, (7, 8, 10, 12, 15)), (11, (10, 15, 20, 25, 30)))
           for a in vals]


def corecost(m, kind, t, k, level, price, r, a):
    if kind == 'marked' and k or kind == 'triangle' and k >= 2 or t == k == 5:
        return 0
    if kind == 'marked' or kind == 'triangle' and k == 1 or k:
        return a
    if not t:
        if price == 3814:
            return a+3
        if price == 3664:
            return a+6
        return 5*a
    q = 2 if kind == 'triangle' else t
    loss = min(a, C(r-q, 5-q))
    if level == 2:
        loss = min(loss, 2)
    if level == 3 and t != 4:
        loss = min(loss, 3)
    if level == 1:
        loss = 1
    return a+loss


def packs(j, t=7):
    if t == 1:
        yield {}
        return
    for v in range(j//t+1):
        for a in packs(j-t*v, t-1):
            yield {**a, f'center{t}': 10*v}


@cache
def rosters(p):
    """Caps tied to the same distribution of copies across marked HM blocks."""
    z, side = p.z, p.mode
    limits = {7: (12, 13, 14), 8: (11, 13, 14, 15)}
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
def ordinary_graph(m):
    """Negative of the tenfold degree minimum, including arbitrary star packs."""
    rows = []
    for j in range(m):
        x, d = pos(j-4), pos(2-j)
        r = {mix_name(u, v): -fifth10(m, j, u, v) for u, v in MIX}
        r.update(edge=-5*j, xlo=10*x, xhi=-10*x, dlo=10*d, dhi=-10*d)
        for a in packs(j):
            outgoing = sum(i*a[f'center{i}'] for i in range(2, 8))
            rows.append((j, {**r, **a, 'capacity': -pos(10*x-outgoing)}))
    return support('graph', rows)


def required(p, box):
    """Linear terms in ten times the lower bill, before the support functions."""
    z, m, cl = p.z, p.m, p.trace
    slack = 2*z+p.d-1
    demand = {f'y{j}': ((1+j)*C(z, j)+p.d*C(z-1, j-1))*C(m, 5-j) for j in (3, 4, 5)}
    demand.update(small=4, one=2*p.y*C(m, 4), path=-slack*(4 if z == 6 else 4*z//3),
                  inactive=-(slack-OFFSET[cl]), short=-3, quad=-(slack-4),
                  left=box.lo, right=-box.hi, xlo=box.x, xhi=-box.y,
                  dlo=box.d, dhi=-box.f, trilow=box.tmin, trihigh=-box.tmax)
    if p.d:
        demand.update(double1=3*C(m, 4), double2=4*p.y*C(m, 3), through=-4,
                      hm=-p.hm, pure=-(2*z-7), copies=-4, marked=-p.b)
    elif p.six:
        demand.update(hm=-p.hm, chosen=5*p.selected, intersect=-24, total=p.selected,
                      pure=-(0, 4, 5, 0)[p.mode], copies=-2*int(p.mode == 2),
                      repeat=int(p.mode == 2))
        if p.mode == 3:
            demand.update(block=6, marked=-1)
    elif z >= 9:
        demand.update(hm=-p.hm, marked=-(7 if z == 9 else 9), pure=-16, copies=-8)
    for r, a in SAMPLES:
        demand[f'core{r}_{a}'] = min(C(r, 5), min(a*(m-t)+C(t, 5) for t in range(r+1)))
    for j in ODD:
        demand[f'clique{j}'] = -4*C(z, j)
    return {k: 10*v for k, v in demand.items()}


def rules(p):
    """Signed prices, caps and constraints on the combinations of prices."""
    fixed = set()
    if p.six:
        fixed.add('p4')
    if p.d or p.z not in (7, 8):
        fixed.update(('two', 'three'))
    if not p.selected:
        fixed.add('chosen')
    if p.trace != 2:
        fixed.add('short')
    if p.trace != 3:
        fixed.add('quad')
    if p.trace == 5:
        fixed.add('inactive')
    free = {'chosen', 'edge', 'levy', 'q', 'other', 'p1', 'p2', 'p3', 'p4'}-fixed
    free.update(f'center{i}' for i in range(2, 8))
    limited = {'double1', 'double2', 'y3', 'y4', 'y5'}
    constraints = [{'dd': 1, 'disc': 1, 'one': -1}, {'disc': 15, 'r': -1}]
    constraints.extend({f'close{j}': 1, 'tri': -1} for j in (1, 2, 3))
    mix = {mix_name(u, v): 1 for u, v in MIX}
    constraints.extend([
        {**mix, 'one': -1},
        {**{k: -1 for k in mix}, 'one': 1},
        {**{mix_name(u, v): 3*u+(p.m-3)*v for u, v in MIX},
         'tri': -5, 'trilow': 5, 'trihigh': -5}])
    return fixed, free, limited, constraints


@cache
def budgets(z, d, mode):
    p = Profile(z, d, mode, 0)
    out = []
    for prefix, k in collection(p):
        multiplier = 2 if prefix == 'half' else 1
        choices = counts(ORDER, k, p.b, min(p.hm, ORDER-13+k), prefix == 'all')
        out.append(support(prefix, [(v, {f'{prefix}{i}': multiplier*a for i, a in enumerate(v)})
                                    for v in choices]))
    return out


def features(y, selected, c, s, paid):
    """Variable part of a unit bill, before taking maxima."""
    a, b, d, f = c
    r = a+2*b+3*d+4*f
    row = dict(p1=a, p2=b, p3=d, p4=f, levy=-s, odd=-(s % 2),
               singleton=-pos(a-4), chosen=paid)
    for j in HI:
        row[f'up{j}'] = (y-1)*pos(2*(r-paid)-j+selected)
    for i in range(1, 5):
        row[f'epa{i}'] = -pos(s-i*4-b)
        row[f'epb{i}'] = -pos(i*a-s-4*i)
    for i in range(1, 4):
        row[f'pos{i}'] = -pos(s-i*a-b)
        row[f'neg{i}'] = -pos(i*a-s)
    for j in TAIL:
        row[f'su{j}'] = (y-1)*pos(s-j)
        row[f'sl{j}'] = (y-1)*pos(j-s)
        row[f'sb{j}'] = (y-1)*pos(j-s)
    for j, w, l in LO:
        row[lower_name(j, w, l)] = (y-1)*pos(2*(j-a-w*(2*b+3*d)-8*f)-l*s)
    return row


@lru_cache(8)
def units(z, six, bonus):
    """Cases indexed by group counts, repeat size and number of removed edges."""
    m = ORDER-z
    cases = []
    bounds, start = [], []
    slots = {}
    for c in groups(m):
        if six and c[3]:
            continue
        for same in ((0, 2, 3) if six else (0,)):
            if same and c[same-1] < 2:
                continue
            opts = alternatives(m, c, same, bonus)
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
def rates(z, six, lo, bonus, limit):
    """The exposure term is nondecreasing in e. Evaluate at its lower endpoint."""
    rows = units(z, six, bonus)[3]
    table = np.zeros((len(rows), 2*lo+1), np.int64)
    for i, (u, v, s, l) in enumerate(rows):
        if lo <= s or not l:
            continue
        e = lo-s
        table[i, :2*e+1] = incident(u, v, e, l, bonus, limit)
    return table


@lru_cache(20)
def off_table(z, lo, bonus, limit):
    m = ORDER-z
    table = np.zeros((m+1, 5, lo+1, 2*lo+1), np.int64)
    for u in range(6, m+1):
        for h in range(min(4, m-u)+1):
            for e in range(lo+1):
                table[u, h, e, :2*e+1] = off_unhit(m, u, m-u-h, e, bonus, limit)
    return table


@lru_cache(8)
def payments(z, six, bonus):
    from laminar import L
    m = ORDER-z
    cases, (_, s, _, _, _), start, _ = units(z, six, bonus)
    lengths = np.diff(start, append=len(s))
    totals = [sum(j*t for j, t in enumerate(c, 1)) for c, _, _ in cases]
    values = [sum(t*L(m+1, j) for j, t in enumerate(c, 1))-2*C(m, 4) for c, _, _ in cases]
    return np.repeat(totals, lengths), np.repeat(values, lengths)


@lru_cache(48)
def rebates(z, six, lo, hi, y, f, bonus, limit):
    (u, s, a, w, index), start = units(z, six, bonus)[1:3]
    e = np.maximum(0, lo-s)
    exposed = np.maximum(2*(ORDER-z-u)-f-2*s, 2*e-4*u-y)
    xi = np.minimum(2*e, np.maximum(0, exposed))
    base = a+np.minimum(e*(w-2*bonus), np.maximum(0, hi-s)*(w-2*bonus))
    base += rates(z, six, lo, bonus, limit)[index, xi]
    if lo <= 65:
        r, pay = payments(z, six, bonus)
        h = r-(ORDER-z-u)
        x2 = np.maximum(0, np.maximum(exposed-2*(hi-lo), 2*e-4*u-y))
        table = off_table(z, min(65, 10*((lo+9)//10)), bonus, limit)
        best = pay-2*bonus*(hi-lo)+table[u, h, e, np.minimum(2*e, x2)]
        base = np.maximum(base, best)
    return -np.minimum.reduceat(base, start)


def special_counts(c, same, paid):
    """Pareto upper counts of two- and three-point groups coming from mixed four-sets."""
    for a in range(c[1]+1):
        if same == 2 and a < 2:
            continue
        b = min(c[2], 5+int(same == 3)+2*int(same == 2)-2*a)
        if paid == 1:
            if same == 2:
                continue
            b = min(b, 1+int(same == 3)-a)
        if paid == 2:
            if same or a:
                continue
            b = 0
        if b >= 2*int(same == 3):
            yield a, b


@lru_cache(4)
def unit_rows(z, d, selected, special):
    six = z == 6 and not d
    cases = units(z, six, 0)[0]
    indices, items = [], []
    for i, (c, same, s) in enumerate(cases):
        if (c[3] or same) and not special:
            continue
        for paid in ((0, selected) if selected else (0,)):
            if c[0] < paid or s > 4*(c[0]-paid)+c[1]:
                continue
            row = features(z-d, selected, c, s, paid)
            if special and six:
                for a, b in special_counts(c, same, paid):
                    indices.append(i)
                    items.append(((c, same, s, paid, a, b), {**row, 'special2': a, 'special3': b}))
            else:
                if special and z == 6:
                    row.update({f'special{j}': c[j-1] for j in range(1, 5)})
                indices.append(i)
                items.append(((c, same, s, paid), row))
    return np.array(indices), support('special' if special else 'unit', items)


@lru_cache(24)
def paired(m, y, limit, tmax):
    rows = []
    for q, r, e in product(range(4), range(m+1), range(limit+1)):
        need, disc, dd = pair_credit(m, q, r, e, y, tmax)
        rows.append((q, r, e, need, disc, dd))
    return np.array(rows, np.int64).T.copy()


@lru_cache(24)
def pair_rows(m, lo, hi, y, tmax):
    """Negative pair prices. Keep e on the r=m truncation bin."""
    q, r, e, need, disc, dd = paired(m, y, 10*((hi+9)//10), tmax)
    keep = ((e+4*r >= lo) | (r == m)) & (e <= hi)
    q, r, e, need, disc, dd = [v[keep] for v in (q, r, e, need, disc, dd)]
    small, large = np.maximum(0, lo-e), hi-e
    row = dict(q=-q, r=-r, other=-e, disc=disc, dd=dd, two=np.maximum(0, q-1),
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


@lru_cache(80)
def class_terms(p, bonus):
    return support('class', bills(p, bonus))


def terms(p, box, bonus):
    """Terms subtracted from the tenfold lower bound, with multiplicity."""
    yield 10*p.b, class_terms(p, bonus)
    yield p.m, ordinary_graph(p.m)
    if p.z in (7, 8) and not p.d:
        yield 10, rosters(p)
    for tests in budgets(p.z, p.d, p.mode):
        yield 10, tests
    pair = pair_rows(p.m, box.lo, box.hi, box.y, box.tmax)
    if p.six and p.mode == 3:
        ids = np.array([a[0] <= 1 for a in pair.labels])
        pair = Support('pair', pair.keys, pair.values[ids], pair.fixed[ids],
                       tuple(a for a, ok in zip(pair.labels, ids) if ok))
    yield 10*C(p.y, 2), pair
    amounts = rebates(p.z, p.six, box.lo, box.hi, box.y, box.f, bonus, box.tmax)
    for special, number in ((False, p.y-p.special), (True, p.special)):
        if number:
            ix, block = unit_rows(p.z, p.d, p.selected, special)
            yield 10*number, Support(block.name, block.keys, block.values, amounts[ix], block.labels)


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
