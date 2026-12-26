"""Rank five, the double-demand proof and remaining single-demand tests."""
from pathlib import Path
from neighborhoods import check as local_check
from math import comb as C
from functools import cache
from forty import verify as verify_forty
from thirtynine import verify as verify_thirtynine
from thirtyeight import verify as verify_thirtyeight
from thirtyseven import verify as verify_thirtyseven
from thirtysix import verify as verify_thirtysix
from thirtyfive import verify as verify_thirtyfive
from thirtyfour import verify as verify_thirtyfour
from thirtythree import verify as verify_thirtythree
from thirtytwo import verify as verify_thirtytwo
from thirtyone import verify as verify_thirtyone
from thirty import verify as verify_thirty
from twentynine import verify as verify_twentynine
from large_thirteen import verify as verify_large_thirteen
from thirteen import verify as verify_thirteen
from heavy import verify as verify_heavy
from link import verify as verify_link
from laminar import verify as verify_laminar
from block_paths import verify as verify_block_paths
from palette_growth import verify as verify_growth
from fourteen_centers import verify as verify_centers
from retained_fourteen import verify as verify_retained
from few_units import verify as verify_units
from paired_cycles import verify as verify_paired_cycles
from wide_thirteen import verify as verify_wide_thirteen
from mixed_matchings import verify as verify_mixed_matchings
from no_surplus import verify as verify_no_surplus
from wide_fourteen import verify as verify_wide_fourteen
from unit_fourteen import verify as verify_unit_fourteen
from fourteen import verify as verify_fourteen
from projection import verify as verify_projection
from fifteen_weights import verify as verify_fifteen_weights
from surplus_fifteen import verify as verify_surplus_fifteen
from middle_fifteen import verify as verify_middle_fifteen
from wide_fifteen import verify as verify_wide_fifteen
from triple_fifteen import verify as verify_triple_fifteen
from losses_eleven import verify as verify_losses_eleven
from low_fifteen import verify as verify_low_fifteen
from doubles_fifteen import verify as verify_doubles_fifteen
from four_small import verify as verify_four_small
from two_surpluses import verify as verify_two_surpluses
from strict_surplus import verify as verify_strict_surplus
from size_375 import verify as verify_size_375
from unit_surpluses import verify as verify_unit_surpluses
from paid_fifteen import verify as verify_paid_fifteen
from filled_double import verify as verify_filled_double
from six_double import verify as verify_six_double
from unit_fifteen import verify as verify_unit_fifteen
from last_triples import verify as verify_last_triples
from filled_units import verify as verify_filled_units
from six_units import verify as verify_six_units
from two_unpaid import verify as verify_two_unpaid
from short_tails import verify as verify_short_tails
from unpaid_fifteen import verify as verify_unpaid_fifteen
from sorted_link import verify as verify_sorted_link
from paid_centers import verify as verify_paid_centers
from triple_mass import verify as verify_triple_mass
from triple_units import verify as verify_triple_units
from no_triple import verify as verify_no_triple
from mass_ten import verify as verify_mass_ten
from surplus_degrees import verify as verify_surplus_degrees
from double_ten import verify as verify_double_ten
from two_doubles_five import verify as verify_two_doubles_five
from heavier_five import verify as verify_heavier_five
from three_doubles import verify as verify_three_doubles
from one_double import verify as verify_one_double

def caps(n):
    A = C(n - 1, 4)
    T = [A - C(n - 5, 4) - C(n - 6, 4) + C(max(0, n - 10), 4) + C(n - 7, 2) + 3]
    for t in range(1, 5):
        N = n - 1 - t
        u = 5 - t
        c = A - 2 * C(N - u, 4) + C(N - 2 * u, 4) + 2
        T.append(c)
    T.append(A - C(n - 6, 4) + 1)
    return T

def weak(n):
    N = n - 4
    a = C(N, 4) - 2 * C(N - 2, 4) + C(N - 4, 4)
    return C(n - 1, 4) - C(N, 4) + max(3 * C(N - 3, 2) + N, N + C(N - 1, 3) - C(N - 3, 3), a + 3 - min(C(N - 4, 2), 2 * C(N - 5, 2) + N - 5, 4 * C(N - 6, 2) + 4 * (N - 6) + 1), a + 13 - min(2 * C(N - 4, 2), 2 * C(N - 5, 2) + N - 5, 4 * C(N - 6, 2) + 4 * (N - 6) + 1))

def forest(h, q, t, p):
    slots = 0
    for i, k in enumerate(sorted([2] * p + [3] * t + [4] * q + [5] * h)):
        need = max(0, i - 2 * k + 3)
        if need > slots:
            return False
        slots -= need
        if i < 2 * k - 4:
            slots += 1
    return True

@cache
def sg(n, h, q, t, p=0):
    if forest(h, q, t, p):
        return True
    if t and sg(n, h + 2, q, t - 1, p):
        return True
    if p >= 2 or h * 10 + q * 6 + t * 3 <= C(n, 2):
        return False
    for a in range(3):
        for b in range(3 - a):
            c = 2 - a - b
            if a <= h and b <= q and (c <= t) and (not sg(n, h - a, q - b, t - c, p + 1)):
                return False
    return True

@cache
def check(n, w, h=0, q=0, t=0, v=0):
    """Return None if impossible, otherwise an unresolved state."""
    b = n + w - 7
    A = C(n - 1, 4)
    H = h + q * (n - 4) + t * 2 + v * 4
    D = 2 * C(n, 5) + w * A - H
    if D > b * A:
        return None
    if not w:
        if n == 12 and H < 69:
            return None
        if H * n * C(n - 5, 5) < (n - 5) * C(n, 5):
            return None
        if (sg(n,h,q+v,t) or (h and sg(n,h-1,q+v,t))
                or (n >= 12 and t and sg(n,h,q+v,t-1))):
            return None
        return (n,w,h,q,t,v)
    if n < 12:
        return (n,w,h,q,t,v)
    for x in (0, 1):
        fail = check(n-1+x, w-x, h, q, t, v)
        if fail:
            return fail

    T = caps(n)
    big = A - C(n-5,4) + n-5
    assert big <= T[4]

    @cache
    def batch(a, c, f):
        j = b-a-c-f
        if j < 4 or j == b or h+a+6*(q+f)+2*t+4*(v+c) >= 126:
            return False
        return all(check(m, j+7-m, h+a, q+f, t, v+c) is None
                   for m in range(11, min(n,j+7)+1))

    # Exact counts of type 5, small type 4 and large type 4.
    for a in range(b+1):
        if a*T[5] + (b-a)*T[4] < D or batch(a,0,0):
            continue
        for c in range(b-a+1):
            subtotal = a*T[5] + c*T[4]
            if subtotal + (b-a-c)*max(big,T[3]) < D or batch(a,c,0):
                continue
            for f in range(b-a-c+1):
                if not a+c+f or subtotal + f*big + (b-a-c-f)*T[3] < D:
                    continue
                if not any(batch(i,l,r) for i in range(a,-1,-1)
                           for l in range(c,-1,-1) for r in range(f,-1,-1)):
                    return (n,w,h,q,t,v,a,c,f)

    # No types 4 or 5. Remove a type 3 with two exceptions if present.
    if b*T[3] < D:
        return None
    for x in (0, 1):
        fail = check(n-1+x, w-x, h, q, t+1, v)
        if fail:
            return fail
    if b * max(*T[:3],3*C(n-3,3)+C(n-3,2), min(T[3], weak(n))) >= D:
        return (n,w,h,q,t,v)

@cache
def profile(m):
    rows = []
    for j in range(1, m + 1):
        a, r = divmod(m, j)
        k = j * C(a, 2) + r * a
        i = sum((C(r, t) * C(j - r, 5 - t) * (a + 1) ** t * a ** (5 - t) for t in range(6)))
        rows.append((k, i))
    return rows

def outside(b,d):
    if d == 2:
        return 7 if b <= 20 else 6
    return 4 if b <= 24 else 3 if b <= 43 else 2


def margin(n,w,z,x,y,p):
    scale = 10**6
    assert 12 <= n <= 79 and 0 <= z <= min(n-9,w)
    assert min(x,y,p) >= 0 and x+y <= scale
    m = n-z
    b = n+w-9
    f = outside(b,1)
    total = C(n,5)+w*C(n-1,4)
    marked = total-C(m,5) if z else 0
    floor = min((scale-x)*i+p*k for k,i in profile(m))

    def L(v,t):
        return C(v-1,4)-C(v-1-t,4)

    def bill(c,l,u,a):
        return scale*(c-l)+x*l+y*(l-u)+p*a

    bills = [max(bill(c,L(n,t),L(m,a),a)
                 for a in range(0 if z else t,t+1)) for t,c in enumerate(caps(n))]
    tri = 3*C(n-3,3)+C(n-3,2)
    for j in range(min(z,3)+1):
        a = C(3-j,2)
        u = L(m,a) if j else 3*C(m-3,3)+C(m-3,2)
        bills.append(bill(tri,tri,u,a))
    return (x*total+y*marked+floor-(b-f)*max(bills)
            -f*max(bills[:5]+bills[6:]))


def crossing_test(n,holes=0):
    """One mark. A crossing class contributes one chosen neighbor."""
    m, b = n-1, n-8
    def L(v,t):
        return C(v-1,4)-C(v-1-t,4)

    types = [(c-L(n,t), L(n,t)-L(m,a), a, t-a)
             for t,c in enumerate(caps(n)) for a in range(max(0,t-1),t+1)]
    tri = 3*C(n-3,3)+C(n-3,2)
    types.extend([(0,tri-3*C(m-3,3)-C(m-3,2),3,0),
                  (0,tri-L(m,1),1,1)])
    for r in range(b+1):
        waste = sum((i-2)*C(r,i)*C(m-r,4-i) for i in (3,4))
        for distinct in (True,False):
            if not distinct and r<2:
                continue
            bump = 0 if distinct else (r-2)*C(m-r,2)
            saving = C(max(0,r-6),2) if distinct else 0
            def gap(y,p):
                bill = [max(100*e+y*(d-(0 if g else a*saving))+p*a
                            for e,d,a,g in types if g==i) for i in (0,1)]
                floor = min(100*I+p*E for E,I in profile(m))
                return (floor+y*(2*C(m,4)+waste+bump)
                        -r*bill[1]-(b-r)*bill[0])
            if not any(gap(y,p)>100*holes for y in range(65,101,2)
                       for p in (224925,238525,211725)):
                return False
    return True


def multi_crossing(n,z,y,p,u,extra=0,leaves=3,approx=None,cross_link=None):
    """Unit marks with up to two extra units, accounting for every distribution."""
    assert extra in (0, 1, 2) and leaves in (1, 2, 3, 4)
    scale = 10000
    m, b = n-z, n+z+extra-9
    def L(v,t):
        return C(v-1,4)-C(v-1-t,4)

    assert 0 <= y <= scale and p >= 0 and 0 <= u <= y*C(m-1,3)
    bills = []
    def add(cap, forced, unmarked, edges, crossings, duplicates):
        bills.append(scale*(cap-forced) + y*(forced-unmarked+duplicates)
                     +p*edges-u*crossings)

    T = caps(n)
    if approx:
        zero, one, tail = approx
        # A concentrated class is either centered at a mark, or can be
        # covered by five pairs at an ordinary point and up to tail exceptions.
        add(T[1], T[1]-tail, 0, 0, 0, 0)
        for j in range(min(z, 5)+1):
            add(L(n,5)+tail, L(n,5), L(m,5-j), 5-j, j, 0)
        T[:2] = [zero, L(n,1)+one]
    if cross_link:
        # A unique crossing transversal pair. See thirtyseven.md.
        one, tail = cross_link
        add(L(n,1)+one, L(n,1), 0, 0, 1, 0)
        for j in range(1,min(z,5)+1):
            add(L(n,5)+tail, L(n,5), L(m,5-j), 5-j, j, 0)
    for t,c in enumerate(T):
        for j in range(min(t,z)+1):
            a = t-j
            if not (cross_link and t == j == 1):
                add(c,L(n,t),L(m,a),a,j,0)
            if j<z and t<=leaves and not (cross_link and t == 1 and j == 0):
                # A transversal pair of marks puts the whole class on the marked side.
                marked = c if j else L(n,t)
                if t >= 2:
                    # If there are only unmarked leaves, bound the exceptions
                    # missing the center separately from the through-center link.
                    h = n-1-t
                    outside = C(h,5-t) - (C(h-4,3) if t == 2 else 0)
                    marked = max(marked, c-outside)
                add(c,marked,0,0,a,a*C(m-1,3)-C(m,4)+C(m-a,4))
    tri = 3*C(n-3,3)+C(n-3,2)
    for j in range(min(z,3)+1):
        a = C(3-j,2)
        add(tri,tri,L(m,a) if j else 3*C(m-3,3)+C(m-3,2),
            a,j*(3-j),C(m-2,2) if j==1 else 0)

    rebate = max(u*r-y*(C(r,3)*(m-r)+2*C(r,4)) for r in range(m+1))
    double = max(u*r-y*C(r,4) for r in range(m+1)) if extra else 0
    floor = min(scale*i+p*k for k,i in profile(m))
    demand = C(n,5)+(z+extra)*C(n-1,4)-C(m,5)
    cost = z*rebate
    if extra == 1:
        cost = (z-1)*rebate+double
    if extra == 2:
        cost = (z-1)*rebate+u*m
        if z >= 2:
            cost = max(cost, (z-2)*rebate+2*double)
    return floor+y*demand-b*max(bills)-cost


def unit_cases():
    rows = {
        41: [(4752,20848923,6331769),(4594,18172252,6942252),
             (4166,15951954,5808836),(4166,13881580,6909633)],
        42: [(4705,22271701,7200104),(4502,19451204,7541204),
             (4073,17126768,6239271)]
    }
    proved = set()
    for n, prices in rows.items():
        limit = len(prices)+1
        assert forest(0,limit,0,0) and forest(0,limit-1,0,1)
        assert crossing_test(n,(limit-1)*(n-5))
        proved.add((n,1,1))
        for z, row in enumerate(prices,2):
            margin = multi_crossing(n,z,*row)-10000*(limit-z)*(n-5)
            assert margin>0
            print(n,z,'net crossing margin',margin)
            proved.add((n,z,z))
    return proved


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    local_check(5,False)
    local_check(5,True)
    verify_large_thirteen(forest)
    verify_thirteen()
    verify_block_paths()
    verify_growth()
    verify_heavy(caps, outside)
    verify_link(caps)
    weight_five = verify_laminar(caps, profile, forest)
    verify_centers(caps)
    verify_retained(caps, forest)
    verify_units(caps, forest)
    verify_paired_cycles(caps, forest)
    verify_wide_thirteen()
    verify_mixed_matchings()
    verify_no_surplus(caps, forest)
    verify_wide_fourteen()
    verify_unit_fourteen(caps, forest)
    verify_fourteen(caps, forest)
    verify_projection()
    verify_fifteen_weights(caps, forest)
    verify_surplus_fifteen(caps)
    verify_middle_fifteen(caps)
    verify_wide_fifteen()
    verify_triple_fifteen(caps, forest)
    verify_losses_eleven()
    verify_low_fifteen()
    verify_doubles_fifteen(caps, forest)
    verify_four_small()
    verify_two_surpluses()
    verify_strict_surplus()
    verify_size_375()
    verify_unit_surpluses()
    verify_paid_fifteen(caps, forest)
    verify_filled_double(caps, forest)
    verify_six_double(caps, forest)
    verify_unit_fifteen()
    verify_last_triples()
    verify_filled_units(caps, forest)
    verify_six_units(caps, forest)
    verify_two_unpaid(caps, forest)
    verify_short_tails()
    verify_unpaid_fifteen(forest)
    assert all(n <= 22 and q <= 6 for n, q, z in weight_five)
    verify_sorted_link(caps)
    verify_paid_centers(caps)
    verify_triple_mass(caps)
    verify_triple_units(caps)
    verify_no_triple(caps)
    verify_mass_ten(caps)
    verify_surplus_degrees(caps)
    verify_double_ten(caps)
    verify_two_doubles_five(caps)
    verify_heavier_five(caps)
    verify_three_doubles(caps)
    verify_one_double(caps)
    prices = unit_cases() | verify_forty(caps, profile, multi_crossing)
    prices |= verify_thirtynine(caps, profile, multi_crossing)
    prices |= verify_thirtyeight(caps, profile, multi_crossing)
    prices |= verify_thirtyseven(caps, profile, multi_crossing)
    prices |= verify_thirtysix(caps)
    prices |= verify_thirtyfive(caps)
    prices |= verify_thirtyfour(caps)
    prices |= verify_thirtythree(caps)
    prices |= verify_thirtytwo(caps, forest)
    prices |= verify_thirtyone(caps, forest)
    prices |= verify_thirty(caps, forest)
    prices |= verify_twentynine(caps, forest)
    from check28 import verify as verify_order28
    prices |= verify_order28()
    # Ten-Units.md, Coexistence.md and the linked structural reductions.
    # Run replay-order27.sh for their subsidiary checks including the SAT cases.
    from check_upper import verify as verify_order27
    prices |= verify_order27()
    prices.update({(27, 10, 10), (27, 9, 9), (27, 9, 8), (27, 8, 7), (27, 7, 6)})
    prices.update((27, w, z) for w in range(6, 11) for z in range(6, w+1)
                  if w-z > 1 or (w == 10 and z == 9))
    # Upper-26.md, with the structural checks in replay-order26.sh.
    from check_upper26 import verify as verify_order26
    prices |= verify_order26()
    # one-double.md and double-ten.md exclude the remaining heavier profiles.
    prices.update((26, w, z) for w in range(6, 11) for z in range(6, w+1)
                  if w-z > 1 or (w == 10 and z == 9))
    prices.update((28,w,z) for w in range(6,11) for z in range(6,w+1)
                  if w-z>1 or (w==10 and z==9))
    for line in Path(__file__).with_name('prices.txt').read_text().splitlines():
        n,w,z,x,y,p = map(int,line.split())
        assert margin(n,w,z,x,y,p) > 0, line
        prices.add((n,w,z))
    print(len(prices),'certified profiles')
    for d,stop in [(2,32),(1,80)]:
        def gap(n):
            return d*C(n,5)+C(n-1,4)-(n+2*d-10)*caps(n)[5]
        dif = [gap(n) for n in range(stop,stop+6)]
        while dif:
            assert dif[0] > 0
            dif = [y-x for x,y in zip(dif,dif[1:])]
        tests = {}
        for n in range(12,stop):
            T = caps(n)
            assert T == sorted(T)
            assert 3*C(n-3,3)+C(n-3,2) <= T[3]
            for t in (2,3):
                N,u = n-1-t,5-t
                star = C(N-1,u-1)+C(N-1,3)-C(N-1-u,3)+1
                assert C(n-1,4)-C(N,4)+max(star,C(N,u) if t==3 else 0) <= T[t]
            A = C(n-1,4)
            assert A > T[5]
            w = 1
            largest = 0
            while (b := n+2*d-11+w)*T[5] >= d*C(n,5)+w*A:
                f = outside(b,d)
                assert f <= b <= (25 if d == 2 else 71)
                if d == 2 or (b-f)*T[5]+f*T[4] >= d*C(n,5)+w*A:
                    if d == 2:
                        if check(n,w) is not None:
                            largest = w
                    elif (n,w,0) not in prices:
                        for z in range(1,min(n,w)+1):
                            if n in (12, 13, 14, 15):  # through unpaid-fifteen.md
                                continue
                            if z <= 4 or (z == 5 and n >= 26):  # four-marks.md, Rainbow-Joint.md
                                continue
                            if n <= 29 and w > 10:  # mass-ten.md
                                continue
                            if (n,w,z) not in prices:
                                # no-triple.md
                                largest = max(largest,min(2, w-z+1))
                w += 1
            if largest:
                tests[n] = largest+1
        print('residue',5-d,'sufficient Q by order',tests)
        if d == 2:
            assert not tests
        else:
            assert tests == dict.fromkeys(range(16, 26), 3)
            assert all(crossing_test(n) for n in (41,42))


if __name__ == '__main__':
    verify()
