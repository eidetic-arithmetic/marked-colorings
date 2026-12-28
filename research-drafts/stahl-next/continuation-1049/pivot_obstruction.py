from itertools import combinations

def check(k, force_middle=True):
    assert k >= 6
    h_core = frozenset(range(k-2))
    j_core = frozenset(range(k-2, 2*k-1))
    left = frozenset(sorted(j_core)[:2])
    x, y, p = 2*k-1, 2*k, 2*k+1
    anchors = frozenset((x,y,p))
    ground = h_core | j_core | anchors
    colors = frozenset("oabd")
    middles = {}
    sites = {}
    sample = min(h_core)

    def defineSite(site, palette):
        palette = frozenset(palette)
        assert len(site) == k
        assert len(palette) == 1+(p in site)
        assert site not in sites or sites[site] == palette, (site, sites.get(site), palette)
        sites[site] = palette

    def defineMiddle(middle, palette):
        palette = frozenset(palette)
        assert len(middle) == k+1
        assert middle not in middles or middles[middle] == palette, (middle, middles.get(middle), palette)
        middles[middle] = palette
        other = ground-middle
        opposite = colors-palette
        assert other not in middles or middles[other] == opposite
        middles[other] = opposite

    u_core = h_core | anchors
    defineMiddle(j_core, "o")
    for i in j_core:
        defineSite(j_core-{i}, "o")
        defineSite(h_core | {x,i}, "d")
        defineSite(h_core | {y,i}, "d")
        defineSite(h_core | {p,i}, "bd" if i in left else "ad")
    defineSite(u_core-{x}, "ad")
    defineSite(u_core-{y}, "bd")
    defineSite(u_core-{p}, "d")
    for dropped in h_core:
        defineSite(u_core-{dropped}, "ab")
    for hole_tuple in combinations(sorted(j_core), 2):
        holes = frozenset(hole_tuple)
        a_row = j_core-holes
        all_left = holes <= left
        all_right = not holes & left

        defineSite(a_row | {x}, "b" if all_right else "o")
        defineSite(a_row | {y}, "a" if all_left else "o")
        defineSite(a_row | {p}, "ab")
        defineSite(h_core | holes, "d")

        defineMiddle(h_core | holes | {x}, "do" if all_left else "d")
        defineMiddle(h_core | holes | {y}, "do" if all_right else "d")
        defineMiddle(h_core | holes | {p}, "bd" if all_left else "ad" if all_right else "abd")
        for dropped in h_core:
            base = (h_core-{dropped}) | holes
            defineSite(base | {x}, "o" if force_middle and all_left and dropped == sample else "d")
            defineSite(base | {y}, "o" if force_middle and all_right and dropped == sample else "d")
            defineSite(base | {p}, "bd" if all_left else "ad")
    for triple in combinations(sorted(j_core), 3):
        base = j_core-frozenset(triple)
        defineSite(base | {x,y}, "o")
        defineSite(base | {p,x}, "ab")
        defineSite(base | {p,y}, "ab")

    for t,palette in middles.items():
        assert abs(len(palette)-int(p in t)-1) <= 1
        for i in t:
            assert sites[t-{i}] <= palette, (t,i)
    all_readings = list(sites.items()) + list(middles.items())
    for (s,palette),(t,other) in combinations(all_readings,2):
        if not s & t:
            assert not palette & other, (s,t,palette,other)
    union = set()
    switches = set()
    for hole_tuple in combinations(sorted(j_core),2):
        holes = frozenset(hole_tuple)
        a_row = j_core-holes
        first = sites[a_row | {x}] & middles[a_row | {p,y}]
        second = sites[a_row | {y}] & middles[a_row | {p,x}]
        assert len(first | second) == 1
        union |= set(first | second)
        # Alternative old-lift switch sends every off-p row to o.
        switched = sites[a_row | ({y} if not holes & left else {x})]
        assert switched == {"o"}
        switches |= set(switched)
    assert union == {"a","b","o"}
    assert switches == {"o"}
    print(f"{k=} {len(sites)=} {len(middles)=} force_middle={force_middle} passed")

if __name__=="__main__":
    for k in (6,7,8,9,10):
        check(k)
