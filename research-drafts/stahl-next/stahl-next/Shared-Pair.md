# Two colors meeting the same triple

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sharp 105 on twelve points

Let green, red and blue be three intersecting families of five-sets
on twelve unmarked points. Suppose green and red both meet a triple
$T$ in every member. Assume also that on each four-set outside
$T$, neither green nor red takes **all three** extensions into $T$.
Then at least **105** sites are missed, even among the 504 sites
meeting $T$ at most once.

In particular this holds if green and red have transversal pairs
with a point in common. Use their union as $T$, adding one point
if needed. There is no restriction on double traces for either
pair. In the general statement both colors may have double
extensions, with the omitted indices varying from site to site.

The bound is sharp even with distinct transversal pairs. Take a
star at $b$, strict majorities on disjoint blocks of sizes three
and seven outside $b$, and one spare point. Choose two points
$a,x$ of the three-block and let $T=\{a,b,x\}$. The misses
use the spare, one of the three-block and three of the seven-block,
giving $3\binom73=105$.

### Proof

Keep a single color at every covered site. On the remaining nine
points group each four-set $A$ with its three extensions into $T$
and its complementary five-set, counting just the four five-sets.
Let $F$ be the family of groups with no losses. In such a group
the complementary site is blue and the extensions are split two
to one between green and red. At a disjoint four-set the doubled
color is impossible on every extension, and the other can only
use its original index. In particular $F$ is intersecting.

Let $N(F)$ denote the family of four-sets disjoint from at least
one member of $F$, and let $H$ be those in $N(F)$ with only one
loss. Each member of $H$ must use blue on at least two extensions.
Indeed, covering its complementary site with blue would allow at
most one covered extension. Thus $H$ is intersecting too. There
are at least
$$
        126-|F|+|N(F)\setminus H|\ \ge\ 126-21=105
$$
losses by the inequality below.

## Matching after deleting an intersecting family

For arbitrary intersecting families $F,H$ of $k$-subsets of an
$n$-set put
$$
        D(F,H)=|F|-|N(F)\setminus H|.
$$
Equivalently we ask how many members of an intersecting family
might fail to find distinct disjoint partners outside another
intersecting family. Indeed, Hall's theorem takes the maximum of
this difference over subfamilies of $F$. Here are the sharp maxima.

| Rank | Order | Maximum | Ordered pairs checked |
|---|---|---|---|
| 2 | 5 | 1 | 4 |
| 3 | 7 | 5 | 36 |
| 3 | 8 | 1 | 36 |
| 4 | 9 | 21 | 5,184 |
| 4 | 10 | 14 | 5,184 |
| 4 | 11 | 1 | 5,184 |

At $n=2k$ the maximum is $\binom{2k}k/2$, by using opposite
orientations of every complementary pair. For $n\ge3k$ the
maximum is zero. Each left vertex has $\binom{n-k}k$ possible
partners before excluding $H$. By Erdős–Ko–Rado at most a
fraction $k/(n-k)\le1/2$ of these are excluded, and each right
vertex has at most this fraction of its neighbors in $F$. Count
edges to obtain the bound, attained for $F$ empty.

This covers every order for ranks two through four. For sharpness
in the table take two stars with different centers, giving
$\binom{n-1}{k-1}-\binom{n-2}k$. One can always obtain one at
$n<3k$ by using a single left vertex and excluding its entire
neighborhood.

### Shift first and complete only for matching

Use [opposite shifts](Opposite-Shifts.md#opposite-shifts), moving
$F$ left and $H$ right. The new disjointness neighborhood is
contained in the right shift of the old one. To see this, fix an
exchanged pair of sites, the first using the left point and the
second the right. A new witness disjoint from the first either
avoids both points or uses the right point with its mate present.
In either case both sites had old witnesses. A witness disjoint
from the second gives an old witness at one of the sites. At a
fixed site disjointness is unchanged by exchanging the two points.

Shifting two lists in the same direction cannot increase the
size of the first minus the second as a set difference. Thus
$D$ can only increase. After termination enclose the two shifted
families in the [completed lifts](Opposite-Shifts.md#a-single-finite-list-for-every-order)
$L,R$ in the respective orders.

Completing $F$ could add many new neighbors. Instead find a
matching from $L$ to sites outside $R$, with each pair disjoint,
leaving at most the claimed number of unmatched members of $L$.
Restricting the matching to the shifted $F$ leaves at most that
many unmatched, and all partners are outside the shifted $H$.
Thus the matching bounds the original difference.

Run `leancap-run python3 -B neighbor_matching.py` here. The
[checker](neighbor_matching.py) uses the existing ideal enumeration,
then tries augmenting paths for each ordered pair of lifts. It
checks distinctness, disjointness and exclusion of $R$ on the
resulting edges. Only the exhibited matching size is needed.
