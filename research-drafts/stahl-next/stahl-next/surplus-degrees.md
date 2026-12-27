# Near a triangle on eighteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A degree obstruction

Take a minimum-mass first failure of mass ten with
$n=22$ or $23$. The following profile in the
[usual classification](paid-centers.md#charges-on-any-smaller-ground)
is impossible.

* Four small classes, none with just two exceptions at any point.
* Eleven large classes with four common points in their exceptions.
* Four marked Hilton–Milner classes at units and $n-18$ more
  Hilton–Milner classes at ordinary centers. These are all
  the remaining classes.

The four at units include all copies there. We need no information
on how the eleven classes are assigned. The key is to use near
equality in the incidence count **at every ordinary point**.

## A restriction lemma

Let $\mathcal A$ be any intersecting family of five-sets and
$M$ an eighteen-point set. Suppose at least $1467$ members
are inside $M$, within three of triangle size $1470$ or larger.
One of the following holds.

* At some $x\in M$ all members of the **original** family missing
  $x$ can be covered by two four-sets, meaning that each member
  contains at least one of them.
* The restriction is contained in a triangle.
* The restriction is contained in the family given by a point
  $x$ and a triple $R$ off it. Use all sites through $x$ meeting
  $R$ and all sites containing $R$.

Both containing families in the last two cases have size $1470$.

### High diversity

Extend the restriction to a maximal intersecting family to
find a transversal pair. Indeed a star has one, and the
[bound without a pair](five.md#normalization-and-capacities)
is $1298$. In the restriction itself choose the endpoint $x$
of greater or equal degree. Let $g$ count members missing $x$.
The four-sets off $x$ disjoint from some such exception number
at most $913+g$, since $\binom{17}4-1467=913$. Also they avoid
the second endpoint, and there are at least $g$ members through
$x$ avoiding it. With the
[Kruskal–Katona bound](thirteen.md#forcing-two-or-three-frequent-points)
on the four-shadow of the complementary twelve-sets,
$$
      K(g,12,4)\le\min\{913+g,\ \tbinom{16}4-g\}.
$$
This leaves $0$–$15$, $22$–$25$, $88$–$91$ and $452$–$455$.

For a degree $d$ in the $g$ exceptions, split the shadow
according to whether that point occurs. This requires
$$
        \max\{K(d,12,4),K(g-d,11,4)\}+K(g-d,11,3)\le913+g .
$$
In the last two intervals degrees below $g$ are therefore
at most 13 and 91 respectively. Summing to $5g$ forces a
common triple and a common pair respectively. A member through
$x$ missing the triple would leave at most $91-\binom{10}2$
exceptions. One missing the pair would leave at most
$455-\binom{11}3$. Both are impossible. This proves the
last two alternatives in these intervals.

### Projecting the whole original list

Now $g\le25$. Project every original exception onto $M$, and
take **all five-set extensions** of every projection inside
$M-x$, forming a family $\mathcal B$. A four-set at $x$
disjoint from any of these extensions is forbidden by the
original exception. Thus at most $938$ four-sets are forbidden
by $\mathcal B$. Two disjoint five-sets alone forbid
$2\binom{12}4-\binom74>938$, so $\mathcal B$ is intersecting.

With at most two members the projections are already whole
five-sets and the first alternative holds. Otherwise all
members have a common triple $R$. To check this, use the
[prefix enumeration](heavy.md#two-four-sets-suffice-above-triangle-size)
through four sets with the bound 938. Every triple or
quadruple of sets passing it has three common points.
If the full list failed, take a first set and witnesses
missing three different points of it.

Off $R$ the members of $\mathcal B$ give edges on fourteen
points. Let $P$ count the four-sets meeting every edge.
The size in the restriction is at most
$$
                   \binom{17}4-\binom{14}4+P+g,
                   \qquad P+g\ge88 .
$$
In particular $P\ge63$. Two vertices cover all edges.
Indeed otherwise start with two disjoint edges. For each
surviving candidate pair using one endpoint from each,
add an edge avoiding it. Keep branches with at least 63
four-covers. On exhausting the pairs the only surviving
prefix is a matching of three with $P=76$, and adding
any fourth edge fails. But then $g\le3$ since the restriction's
exceptions are in $\mathcal B$.

For each of the two covering vertices take it together with
$R$. These four-sets cover even the original exceptions.
Otherwise extend the projection of a missed exception avoiding
one missing point of each four-set. This contradicts the
definition of $\mathcal B$ and proves the lemma.

## Returning to the profile

Delete the $n-18$ ordinary centers and their classes, padding
with ordinary points. On eighteen points the four small
classes retain at most triangle size by
[projection](projection.md#theorem), and
$$
 4T_5(18)+11T_4(18)+4\cdot1470
          =\binom{18}5+10\binom{17}4-2.
$$
There are at most five losses, leaving at most three units
of slack. Thus every small class retains at least $1467$.
Every four-point class has exactly two exceptions, both
retained, and retains its center. Indeed a long list costs
at least $\binom{10}2-1=44$ extra, and a projection of an
exception to four or fewer points forbids $\binom{13}4$
or more at the center. Maximality gives the full two-exception
family there. The four remaining Hilton–Milner classes keep
their blocks since all six points are marked.

If the first alternative of the lemma occurs for any small
class, replace that class and the large classes by full
stars on the original ground. This leaves three classes,
at most $n-14+22\le31$ individual losses and two four-sets.
The [sorted test for three remaining classes](triple-mass.md#using-the-two-charges-together)
requires at least 42 after charging four per four-set,
whereas we have at most 39. Indeed at most 45 actual losses
are possible on eleven points, and with twelve nonpositive
entries we can use the [ordinary square bound](square-cover.md#theorem).

We may therefore complete the four small restrictions to
the indicated families of size $1470$. The total deficit
is still at most five, so the total excess is at most three.
At each ordinary point the degree differs from its demand
by an integer in $[-5,3]$.

### The degree equation

At an ordinary point use baseline degrees 395 per
Hilton–Milner class, 350 per four-point class and 287
per completed small class. These are their degrees away
from the defining points, obtained by subtracting the
size at seventeen. All four Hilton–Milner contributions
are exact. Each four-point class uses a center, a common
four-set and two other leaves in its exceptions. The
increments over baseline at those three kinds of points
are respectively $1370,212,46$. For example a leaf has
degree $\binom{16}3-\binom{12}3+\binom{11}2+1$.
A triangle adds $2\cdot364$ at each of its three points.
The other completion adds $3\cdot364$ at the center and
$364$ on the triple.

The demand at an ordinary point is
$\binom{17}4+10\binom{16}3$, exceeding the summed baseline
by 1402. Thus we need
$$
       -5\le1370a+212q+46l+364b-1402\le3
$$
with $a,q,l,b$ nonnegative integers, $a+q+l\le11$ and
$b\le12$. The only answer is $(0,1,10,2)$. But at least
eight points are ordinary and only $2\cdot11$ leaf
occurrences exist. This proves the exclusion.

Run `leancap-run python3 -B surplus_degrees.py`. The
[checker](surplus_degrees.py) implements the two shadow
counts, prefix and edge checks and the degree equation.
