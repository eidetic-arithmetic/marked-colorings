# An exceptional pair with both singleton palettes full

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

On eleven ordinary points, the pair bounds in the
[palette growth problem](Upper-25-Palette-Growth.md#theorem) do
not imply the singleton bounds. This remains true with four
rows of size four with disjoint ordinary projections. The two
points with full palettes can belong to the very same row and
to no other row.

Write the ordinary points as $a,x,0,\ldots,8$ and put $Y=\{0,1,2\}$.
The first three labels are used once each, on the complements
in $\{0,\ldots,8\}$ of
$$
               \{0,1,3,4\},\qquad \{0,2,5,6\},\qquad \{1,2,7,8\}.
$$
These complements are five-sites. The displayed four-sets
intersect pairwise at the three points of $Y$ and have empty
triple intersection. Write $B=\{x,0,\ldots,8\}$ and
$S_*=\{x,0,1,2,3\}$.

A fourth label covers $S_*$ and every site through $a$ meeting
$S_*$. Use two further labels $G,H$ on the other sites. On $B$
use $G$ when the site contains $x$ and meets $Y$, or when it
contains all of $Y$. Use $H$ on the remaining sites, including
every site through $a$ avoiding $S_*$. Opposite sites on $B$
have opposite $G,H$ labels whenever neither was already colored.
A site on $B$ disjoint from an $H$-site through $a$ contains at
least four points of $S_*$, so has another label. This proves
properness.

Take a row with ordinary projection $\{a,x\}$ and two reserved
marks. Pad with the three disjoint projections $\{0,1\}$,
$\{2,3\}$ and $\{4,5\}$, each with two reserved marks. These
extra rows only weaken the pair bounds. Every ordinary pair
must meet all sites of two names, except at a row projection
where one suffices, to leave at most four or five visible names.

A pair in $B$ meets at least two of the three singleton sites
unless it is $\{x,y\}$ for $y\in Y$. Such a pair meets one
singleton site and every site with label $G$. A pair $\{a,b\}$
with $b\ne x$ either meets two singleton sites, or has $b\in Y$
and also meets every site of the fourth label. The pair $\{a,x\}$
meets the fourth label and has its row allowance. All pair
bounds hold. Both singleton palettes at $a$ and $x$ are the
whole six-name palette. In particular their equal palettes
cannot be ruled out from the pair caps alone.

Run `python3 -B upper25_palette_example.py` for a direct check
on the 462 ordinary sites. The example does not supply mixed
site palettes.
