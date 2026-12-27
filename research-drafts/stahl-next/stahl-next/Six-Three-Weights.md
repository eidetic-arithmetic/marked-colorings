# Three arbitrary point weights at rank six

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $n\ge12$ and put arbitrary nonnegative integer weights of total
$W$ on at most three points. Give each six-set $S$ a palette of
$1+e(S)$ names, where $e(S)$ is its weight. If disjoint sets have
disjoint palettes, the exact price is **$n-10+W$**.

The key estimate is about ordinary proper colorings alone.

## Growth from three deletions

Let $m\ge14$ and give each six-set of an $m$-set a single name
with disjoint sets receiving different names. Suppose deleting
any triple leaves at most $m-9$ names. Then

* deleting any point leaves at most $m-4$ names,
* the entire ground uses at most $m$ names.

Here and below, a deletion retains the sites avoiding the deleted
points. We will prove the estimate by bounding how many names can
be gained on adding a point. At the smallest order two individually
possible steps turn out to be incompatible.

### Application to three marks

The upper bound uses ordinary Kneser coloring and one star for each
weight unit. Use complementary pairs at twelve, Erdős–Ko–Rado at
thirteen and the earlier results for
[orders fourteen and fifteen](Three-Columns-Near.md) and
[order sixteen](Three-Columns-Extreme.md#theorem).

Now $n\ge17$. If $n-11+W$ names suffice, choose one name on each
site avoiding the three designated points. With $m=n-3$ and
$p=m-10$, deleting any ordinary triple leaves at most $p+1=m-9$
names by adjoining all the marks to that triple.
Apply the [anchored criterion](Three-Columns-Anchors.md#a-criterion-with-varying-ranks)
with $h=5$. A deficit three is already excluded there and the
two deficits four by the [pair lemma](Five-Pair-Deletion.md#pair-deletion-lemma).
The only other pair to check, up to exchange, is $(4,5)$.
Here one anchor is a point and the other is empty. The second
list has at most $m-4$ names by the growth estimate, whereas the
critical size is $p+10=m$. Thus the criterion forces $p+11=m+1$
ordinary names, contradicting the other half of the estimate.

## A single addition

Consider a proper coloring of the six-sets on $N$ points.
Suppose every point deletion leaves at most $N-b$ names.
Write the total number of names as $r=N-b+t$. The following
bounds include two exceptional profiles detailed below.

| $b$ | Ground | Bound on $t$ |
| --- | --- | --- |
| 7 | $N\ge13$ | 2 |
| 7 | $N=12$ | 3 |
| 6 | $N\ge14$ | 3 |
| 5 | $N=13$ | 4 |
| 4 | $N\ge14$ | 4 |

Call the intersection of the sites of a name its core. For the
second row at $t=3$, **two names cover all but at most twelve
sites**. For the fourth row at $t=4$, **at least nine points
are in exactly four cores**.

### The tests

Every point belongs to at least $t$ cores, since those names
are precisely the ones lost on deleting it. Write $c_i$ for
the number of cores of size $i$. Thus
$$
 (N-6)t\le6(N-b),\quad
 \sum c_i=r,\qquad\sum (6-i)c_i\le6r-Nt.
$$
For $j=0,c_1$ delete $j$ points, including all singleton-core
points in the second test, padding as necessary. Put $v=N-j$.
A class of core size $i\ge1$ can supply at most
$\binom{v-i}{6-i}$ remaining sites, with zero allowed when the
core is hit. An empty-core class is intersecting and supplies
at most $\binom{v-1}5$ when $v\ge12$ by Erdős–Ko–Rado, and
at most $\binom v6$ otherwise. The combined capacity must be
at least $\binom v6$. In these tests $c_1\le N$ follows from
the deficit bound for the parameters being tested.

Read the sizes of the cores in increasing order. A list of
prescriptions passes the [linear forest test](five.md#a-general-cycle-lemma)
if they can be made unstable together by the following rule.
At step $i$ starting at zero, for a core of size $l\ge2$, spend
$\max(0,i-2l+3)$ previously unspent reservations. The step
itself then supplies a reservation if $i<2l-4$.
A size below two or insufficient reservations fails this test.

Schrijver requires $N-10$ names even on the stable six-sets
of an arbitrary cyclic order. Hence we can exclude a profile
in either of the following cases.

* The $t+11-b$ largest cores pass the test.
* For $N\ge13$, after discarding the $t$ largest cores, the
  $12-b$ largest of the rest pass.

For the second test delete any point. This loses $h\ge t$
names. We need $12-b-(h-t)$ further losses, if positive,
to get below $N-11$ names. Even discarding the largest $h$
cores leaves the required prefix of the passing list, and
the surviving cores can only grow on restriction. Equal
or larger sizes in every position preserve a passing test.

### Where the finite check ends

Let $H_i$ count cores of size at least $i$. Bounding all
smaller sizes by $i-1$ gives
$$
       4H_3\ge(t-2)N+2(b-t),\qquad
       3H_4\ge(t-3)N+3(b-t).
$$
For the following ranges, these inequalities ensure at least
the indicated cores **after** discarding the largest $t$.
Each row uses just a lower bound on the sizes.

| $b$ | $t$ | $N$ | List passing the second test |
| --- | --- | --- | --- |
| 7 | $\ge3$ | $\ge24$ | five triples |
| 6 | $\ge4$ | $\ge18$ | five triples and a four-set |
| 4 | $\ge5$ | $\ge18$ | three triples and five four-sets |

For the remaining orders run
[the integer check](six_three_growth.py) with
`python3 -B six_three_growth.py`. It enumerates the core counts by
spending the displayed deficit budget, then applies the two
capacity tests and the two linear forest tests. The only
survivors when testing $t\ge3,4,4,5$ respectively for
$b=7,6,5,4$ are as follows.

* At $(N,b,t)=(12,7,3)$ three profiles remain, each with
  $c_0+c_1=2$ and combined capacity at most twelve for
  all cores of size at least two.
* At $(13,5,4)$ the 23 profiles have total core size at
  most 56. As every point lies on at least four cores, at
  most four points have higher degree.

This proves the table and the additional assertions.

## Two names on overlapping deletions

Suppose now that on thirteen points every pair deletion leaves
at most five names. By the row for twelve, each single deletion
leaves at most eight. We prove that **at most ten names** occur
on thirteen points.

Call a point low if deleting it leaves eight names. For each
low point $x$ there is a pair $G_x$ of names covering all but
at most twelve of the 924 sites off $x$ by the twelve-point
calculation.

**No two low points can have the same pair.** Put $x,y$ six
steps apart in a cyclic order of the thirteen points. The
thirteen six-point windows in this order form an odd cycle
of disjointness by stepping six positions at a time. No window
contains both $x,y$. Under a uniform permutation of the other
eleven points, a fixed site avoiding both occurs with probability
$1/\binom{11}6$, and a site containing just one has probability
$6/\binom{11}5=1/77$. If $G_x=G_y$, at most 24 sites avoiding
at least one of $x,y$ are outside this pair. With positive
probability the whole odd cycle uses only two names, impossible.

**There are at most two low points.** For any two of them,
at least 438 of the 462 sites off both have a name common to
their two pairs. This name is unique since the pairs differ.
If $x,y,z$ are three low points, the names shared at $x,y$ and
at $x,z$ coincide, since each covers all but at most 24 of
the 210 sites off all three. This name then covers at least
$438+438-210=666$ sites off $x$, exceeding the Erdős–Ko–Rado
bound 462.

### The last profile and five triangles

Twelve names are now impossible by the fourth row of the table.
For eleven names each point is in at least three cores, and
all but at most two are in at least four. Thus the total core
size is at least $50$. At $(N,b,t)=(13,5,3)$ the same
[profile check](six_three_growth.py) has 422 survivors before
this test. Just one has core size at least 50, namely
$$
                      (c_0,\dots,c_6)=(1,2,0,0,0,0,8).
$$
It has total 50, so there are two low points $x,y$, on three
cores each, and each other point is on four. There are eight
singleton sites, meaning the sites of the eight names with
core size six.

Write $G_x=\{u,v\}$ and $G_y=\{u,w\}$. As above $u$ covers
at least 438 sites avoiding both $x,y$. Thus $u$ can cover
at most 24 more off $x$ by Erdős–Ko–Rado. On the 462 sites
containing $y$ but not $x$ at least $462-24-12=426$ therefore
use $v$, and similarly at least 426 containing $x$ but not
$y$ use $w$. These are the three nonsingleton classes. The
core of $u$ is empty, and the only possible core point for
$v$ is $y$, hence its core is exactly $\{y\}$. Similarly the
core of $w$ is $\{x\}$. Indeed an additional fixed point
within either of the latter domains permits only $\binom{10}4$
sites, and a fixed point in the first domain only $\binom{10}5$.

Consequently, deleting any pair kills only names with a core
meeting that pair. For $u$ at least $\binom96>24$ sites of
its domain avoid the pair. For $v$ or $w$ if the center is
spared at least $\binom95>36$ sites of the corresponding
domain avoid the pair. Thus at least six distinct cores must
meet every pair. Two points other than $x,y$ are together on
at most two singleton sites. Each of them is together with
$x$ on at most one, and $x,y$ are on none together.

Two singleton sites contain $x$. In the first of them each
of the five other points lies in three further singleton sites,
all among the six avoiding $x$. View these five triples of
sites as five triangles on six vertices. They have disjoint
edge sets, since any two of the five points are together on
at most one further site. They would partition the fifteen
edges of $K_6$, impossible by odd degree. This proves the
ten-name bound.

## From three deletions back to the whole ground

For $m\ge15$, any $m-2$ points see at most $m-9+2=m-7$
names by the first row. Each $m-1$ points therefore see at
most $m-7+3=m-4$ by the $b=6$ row. At $m=14$ each thirteen
points see at most ten names by the overlap argument.
In either case deleting any point leaves at most $m-4$
names. The $b=4$ row gives at most $m$ names globally.
This proves the growth estimate and the theorem.
