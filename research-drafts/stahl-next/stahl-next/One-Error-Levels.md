# Balancing a cube with at most one error on each reading

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Balancing by clipping](Exterior-Balancing.md#the-balancing-point) ·
[Partial predictions](Three-Repeated-Names.md#the-partial-prediction)

## A dimension bound independent of the names

For a positive integer $c$ put
$$
    K=\lceil\log_{8/5}(2c)\rceil,\qquad
    M=c(2K+1),\qquad b(c)=8c^2+16M .
$$

At each corner $x\in\{-1,1\}^d$ record a color $H(x)$ from
an alphabet of size $c$ and an error $e(x)$. The error is
either absent or a single name. Each name belongs to one
axis, or is fixed, meaning it belongs to no axis. Allow
arbitrarily many names per axis and arbitrarily many fixed
names. Suppose that when **both ends of an edge have errors
and the errors differ**, one of the two names belongs to
the axis of that edge.

Then there are two corners, possibly the same, at distance
at least $d-b(c)$
of the same color with one of the following properties.

1. Both errors are absent.
2. Both errors are present and identical.
3. Both errors are present and one belongs to an axis
   on which the two corners differ.

The bound applies also when an error name on a fixed axis
does not change its interpretation under opposition. There
is no quantitative sparsity assumption on the corners in
error.

## Geodesics in a marked face

Suppose every corner of a face has an error. If the
erroneous names at two corners are both fixed or on axes
where those corners agree, the names coincide. Indeed
follow a shortest path within the face. At the first
change of error the new name must belong to the axis just
moved. That axis is never touched again, so at every later
change the name again belongs to an axis just moved. The
final error could not belong to a stationary axis or be
fixed.

In particular, on such a face there is at most one name
per choice of marked axis and its bit, and at most one
fixed name.

## Many distributions on the same face

Write $b=b(c)$ and suppose no such two corners exist.
Then $d>b$, since otherwise one can use the same corner
twice. On the $b$-skeleton of $[-1,1]^d$ use a variable
$z$. Put $L=4c$ and $\tau_j=4^{j-L}$ for $1\le j\le L$.
Write $\mu_j^+$ for the product distribution on corners
with bit means given by clipping $z_i/\tau_j$ to $[-1,1]$.
Use $\mu_j^-$ for the corresponding law at $-z$.
The supports increase with $j$. At $j=L$ the supports are
opposite faces $G,-G$, each of dimension at most $b$.
Every pair from these two faces is at distance at least
$d-b$.

Take the following continuous odd real functions, each
formed as a difference of a test on the plus and minus
sides.

* For each $j$ and each color test the masses with error
  absent and present separately. This uses $2cL$ tests.
* On each side take the average of the $L$ distributions
  of the full state $(H,e)$. Let $\pi$ denote this average
  on that side. Replace each mass $p$ by
  $\max(p-1/(8M),0)$. Give the states distinct real numbers,
  and test the moments of the resulting measure of orders
  zero through $16M-1$.

There are $b$ odd functions. They have a common zero by the
[skeleton form of Borsuk–Ulam](Exterior-Balancing.md#two-elementary-tools).
Fix such a zero. All corners of $G,-G$ have errors. Otherwise
the first tests at $j=L$ would give a common color with both
errors absent. Also, for any color, any two corners with that
color from opposite faces must agree on the axis of either
of their errors whenever the error has an axis. This uses
the assumed failure of the third conclusion.

## The last level of a frequent color

Call a color frequent at level $j$ if its mass there is
at least $1/(2c)$, the same on both sides. For each color
frequent at least once let $j_*$ be its last frequent
level.

Consider all the erroneous axes used on the plus side
in this color at **earlier** levels. Each such axis is
free in the support at the level of its occurrence.
Otherwise all corners in the opposite support at that
level have the opposite bit, and some have the same
color by the first tests. Hence $|z_i|<\tau_j$ and
$|z_i|/\tau_{j_*}<1/4$ for every such axis. At level
$j_*$ each value of this bit has probability at most
$5/8$.

Every corner of this color on the minus side at level
$j_*$ must agree with all these earlier occurrences on
their erroneous axes. By independence, if there are $k$
distinct such axes, then
$$
                              1/(2c)\le(5/8)^k .
$$
Thus $k\le K$. By the geodesic observation all these
earlier occurrences together have at most $2K+1$ different
names, allowing also a fixed name.

Each level has at least half its mass in frequent colors.
Discard the last frequent occurrence of each color, losing
at most $c/L=1/4$ in the average. We have shown that on
the plus side at least $1/4$ of $\pi$ is carried by at most
$M$ states. Hence the measure after subtracting the cutoff
is nonzero. On either side that measure has at most $8M$
atoms. Equality of the tested moments forces the resulting
measures to coincide by the Vandermonde identity on the union
of their supports. This gives a common state across $G,-G$,
contrary to the second conclusion. This proves the bound.

## A binary distance corollary

Suppose there are $2sn+3$ complementary binary labels on
$J(2n,n)$ with distance at most $2s+1$ on exchanges.
Write $r$ for the first distance with excess at least three
above $2s$ times Johnson distance. Consider a matching
cube with $d$ varying pairs and a fixed part of size
$n-d$. Suppose on that cube the labels have the following
description.

* Each varying point has a disjoint list of $s$ labels
  predicted by its membership, allowing fixed sign changes.
  Some additional disjoint labels have fixed predictions.
  At most one prediction fails at each corner.
* The remaining labels together have at most $c$ readings
  on the cube.

Then
$$
                              n-d+b(c)\ge r .                   \tag{1}
$$
Use as color the reading of the remaining labels. An
error on a varying point belongs to the corresponding
axis. Errors in fixed predictions are fixed names.
If two different errors on an edge were both off the
moving axis, the distance would be at least $2s+2$.
Thus the dimension bound applies. In each of its three
conclusions the excess of the two corners is at most zero.
Indeed a differing error on a moving axis saves one, and
a differing error elsewhere can add only one. Complementing
one corner therefore gives excess at least three at
distance at most $n-d+b(c)$.

## A bounded number of short lists at five units

Take a [shortest five-unit interval](First-Five-Units.md#a-zero-on-the-exterior)
with $m=n-t<r$ and $\lceil t/2\rceil<q$, in any
complementary monotone extension. Suppose there are
$a$ short common lists among all its rows and columns.
Then
$$
                           m+a+b(2^{5+a})\ge r .                \tag{2}
$$
No minimization or full list hypothesis is needed.

The [endpoint calculation](First-Five-Units.md#a-zero-on-the-exterior)
gives disjoint common lists predicting the membership of
the $2t$ internal points with $s$ names per point except
for one shortage at each short list. All these lists lie
among the $2st+5$ labels distinguishing the two ends.
Match within each of the two internal pools, leaving a
cross pair if $t$ is odd. Every transversal has a middle
rank and is at distances less than $q$ from both ends.
At those ranks all names outside the endpoint differences
are constant, and among the common lists there is at most
one error by the
[partial prediction](Three-Repeated-Names.md#the-partial-prediction).
This prediction only uses the two distances being at
least two and less than $q$, valid since $t\ge2r-1\ge5$.

Fix an arbitrary choice in each pair containing a short
point. There are at most $a$ such pairs. The remaining
dimension is at least $t-a$. Include the lists on the
fixed pairs and the labels constant between the ends
among the fixed predictions. Only $5+a$ labels are
now outside all predictions, so (1) proves
(2). In particular the estimate covers both shortened
rows and shortened columns uniformly.
