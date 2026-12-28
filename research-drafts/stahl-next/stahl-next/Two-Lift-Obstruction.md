# A sharp obstruction to contracting two lists

**Jason Gray and Nick Etz**

Research, construction and writing assisted by OpenAI models.
Sol checked the point permutations, the disjointness margins
and the use of the two lifts.

[Ordered transfer](Pivot-Transfer.md#the-two-sides-of-a-marked-contraction)
· [Earlier obstruction on bare sites](All-Pair-Contraction.md#the-theorem)
· [Rewriting two names there](Two-Name-Rewrite.md#two-different-costs)

## Every pair and every preliminary choice

Fix $h\ge2$, let $k$ be sufficiently large in terms of $h$, and
put $n=2k+h$. Take the $n$ point names and $h+2$ other names.
Use $k+1$ names on each $k$-set, with disjoint lists on disjoint
sets. This is the conjectured price at unit marks and base one.

**Theorem.** There is a single such coloring $P$ with the
following property. Delete **any** two points $x,y$. Write
$M=N-\{x,y\}$, $r=k-1$. At each $r$-set $A$ of $M$ form
any preliminary list of $r+2$ names
$$
          L_A\subseteq P_{A+x}\cup P_{A+y}.
$$
Allow arbitrary mixing of the two lifts. Now give the rows
**any** proper lists $Q_A$ of at least $r+2$ names in the
same palette. Then
$$
 \left|\bigcup_A (L_A\setminus Q_A)\cap N\right|\ge n-1.          \tag{1}
$$
Here $N$ denotes the point names. Moreover at least
$c_h4^k/k^{30h+5}$ different rows must use a name **outside
the entire union** of their two lifts, for a constant $c_h>0$.

Conversely, after any deletion one may specify any one point
$z\in M$, choose just one lift at each row and construct the
proper $Q$ keeping every preliminary occurrence of $z$.
Thus $n-1$ in (1) is sharp. We give the simultaneous repair.

The target is the genuine smaller problem with unit marks and
base two. Its conjectured price is $(n-2)+4+h=n+h+2$, exactly
the original palette. The theorem requires no preservation of
old bare sites. The hypotheses on the price matter. A saving
would have **one fewer** name, and this example gives no such
saving.

## A collection of odd cycles

Distinguish $h-2$ singletons and one unused point. Divide the
remaining $2k+1$ points into three odd blocks $B_i$ with sizes
differing by at most two. For a set $S$ write
$$
                   d_i(S)=|S\cap B_i|-|B_i|/2.
$$
The distance used below is
$$
             \rho(S,T)=\min(|S\triangle T|,n-|S\triangle T|).
$$
This is Hamming distance modulo complement and satisfies the
triangle inequality. Disjoint $k$-sets have distance at most $h$.

For each possible deletion $\{x,y\}$ and each unordered pair
of distinct point names $\{p,q\}$, take many circles as follows.
A circle orders $2k-1=2r+1$ points of the three blocks avoiding
$x,y$. Take every $r$-window as a row $A$. Advancing by $r$
positions gives an odd cycle of disjoint consecutive rows.
Call the $2(2r+1)$ sites $A+x,A+y$ its centers. Require

* $\max_i |d_i(A)|\ge 100\sqrt{k}$ at every window,
* any centers of different circles, including circles used
  for different tests, have distance greater than $30h$.

We will [prove the packing](#packing-the-circles) with at least
$$
                  g=\left\lfloor
             c'_h\binom{2k-1}{k-1}/k^{30h+6}
                         \right\rfloor                             \tag{2}
$$
circles per test. Just one per test already suffices for (1).

## Permuting point names and paying at the boundary

First give every site one ordinary name from the $h+2$
nonpoint names. The eligible names are a singleton present
and any block in which the site has strict majority. Choose
any one if available, and the default name $d$ otherwise.
The default sites take the lower half of each odd block
and the unused point, since their sizes sum to just $k$.
All these classes are intersecting.

At each window $A$ make the same ordinary choice at $A+x$
and $A+y$, using a block in which $A$ already has strict
majority. Such a block exists since $\sum_i d_i(A)=O_h(1)$
and one absolute deviation is large. These prescriptions are
consistent because the centers are distinct.

Around a circle use the distance $t(S)$ to its set of centers.
Choose disjoint transpositions mapping the set $\{x,y\}$ to
$\{p,q\}$, fixing their common points. There are at most two.
For each transposition distinguish the old anchor $a\in\{x,y\}$
and the other point $b$. Give the transpositions distinct radii
from $3h,8h$. Apply a transposition to the point names of $S$
if $t(S)$ is at most its radius $R$. Start with the resulting
$k$ point names. The neighborhoods of different circles do not
interfere.

Whenever $|t(S)-R|\le h$ and $a\in S,b\notin S$, suppress the
name supplied by this pair at $S$ and use $d$ in its place.
A site has at most one such payment. At every paying site
some absolute block deviation tends to infinity with $k$,
since $S$ or its complement differs from a center in at most
$9h$ points. The deviations sum to $O_h(1)$, so there is a
positive deviation larger than one. Hence $S$ was not already
using $d$ and meets every original default site.

Two paying sites meet. Within one boundary they contain its
distinguished point $a$. Distinct boundaries are separated
by more than $h$ in $\rho$. For disjoint sites the only possible
point-name conflict would come from straddling a boundary.
Both sites are within $h$ of that radius because the distance
function is 1-Lipschitz. A conflict of the transposed pair
requires one site containing only $a$ and the other only $b$
of that pair. The first site has paid. This proves properness
and the exact list sizes simultaneously.

## Why almost every point name must move

On a circle the same permutation $\pi$ applies at every center
and no boundary payment occurs there. Thus
$$
 P_{A+x}\cup P_{A+y}
           =\pi(A)\ \sqcup\ \{o_A\}\ \sqcup\ \{p,q\},
$$
where $o_A$ is the common ordinary choice. No requirement
that $A$ avoid $p,q$ is needed. If every $Q_A$ on the circle
contained at least one of $p,q$, choosing one at each row
would two-color the odd cycle. Thus some row has neither.
It uses a name outside the displayed union and discards a
preliminary use of $p$ or $q$. All tests use distinct rows
for this deletion. Equations (2) and the central binomial
estimate give at least $\binom n2g\ge c_h4^k/k^{30h+5}$
such rows. The point names suffering a loss meet every pair,
proving (1).

## Keeping one specified point name

Fix the deletion $x,y$ and $z\in M$. At each row take as $L_A$
one old lift avoiding $z$ if possible. Thus we must preserve $z$
only when both lifts have it.

### The point names on the smaller ground

Use as point names the $n-2$ points of $M$. Start with the
$r$ names of the row itself. For each circle, now including
circles for other deletions, use its distance on rows
$$
             t'(A)=\min\{t(A+x),t(A+y)\}.
$$
On disjoint rows these readings differ by at most $h$, by
comparing **opposite** lifts in both directions. Only one
circle can be within $9h$ of a row, and disjoint rows cannot
be within $9h$ of different circles. For the latter claim
use lifts attaining the minima. Even two lifts using the
same deleted point are at distance at most $h+2$ for
disjoint rows.

Keep just those transpositions involving $z$ whose other
point also lies in $M$. Use their old radii, boundary rules
and distinguished points with $t'$ in place of $t$. For now
leave a vacancy at a suppression. As in the original construction
these point names are proper and the rows with vacancies
are pairwise intersecting.

Suppose both old lifts have $z$. If a transposition of $z$
with another retained point was kept nearby, the lift attaining
$t'$ makes exactly the same decision on this pair as the row.
It uses the same input bits on the pair and the identical
suppression rule. Thus $z$ is still present. If instead the
nearby transposition of $z$ used a deleted point, the old lift
avoiding that deleted point could not have $z$ unless $z\in A$.
No other circle can act on either lift. In this case $z$
has stayed a star at the row. Away from any action on $z$ the
claim is immediate.

### Making one extra name available at every vacancy

The $h+4$ other names, including $x,y$, first give two names
per row. On $M$ use $h-2$ singletons and three **even**
blocks of total size $2k$. Take them within $O_h(1)$ edits
of the old blocks, possible by adjusting parity and sizes
after the deletion. Assign one name to each singleton and a
pair to each block. Write $v_i$ for deviation from half the
new block size on the row. Each present singleton offers
its name. Each block offers $1+v_i$ names clipped to $[0,2]$.
At zero deviation choose between its two names by orienting
complementary halves oppositely, for instance by one fixed
point of the block.

All offers are proper. Disjoint half readings have to be
opposite halves. Before clipping the total is
$r+3-k=2$, and any upper clipping still gives two offers
in that block alone. Choose two offered names everywhere
subject to the following rule.

When $\max |v_i|\ge 20h$ the largest deviation is positive,
in fact at least $9h$, and the smallest is negative. If the
largest exceeds the second largest by more than $4h$, take the
pair of the largest block. Otherwise take one designated name
of each of the top two blocks. Fix the designated name of
each block once. The second deviation in this case is at least
$5h$. These bounds follow from
$\sum_i v_i=-1-|\{\text{present singletons}\}|$.

At a vacancy the largest absolute deviation tends to infinity
uniformly, by the old distance condition and the bounded edits.
On any disjoint row the three deviations are the negatives of
the new block readings at this vacancy minus the respective counts
of the $h$ unused points in the blocks. Thus every disjoint
row uses the rule above, and a fixed block of large positive
deviation at the vacancy is excluded from its top choices.
Among the other two blocks their difference of deviations
varies by at most $2h$ over all disjoint rows. Hence those
rows cannot use both full pairs. They use at most **three
distinct names altogether**, allowing also the two designated
names when the top readings are close.

Avoid these three and the two names already used at the
vacancy. Among $h+4\ge6$ names at least one is available.
Fill independently at every vacancy, since their rows are
pairwise intersecting. This proves the stated sharpness.

### A separate consequence for nonuniform demands

On any $2r+h$ points, $h\ge2$, distinguished as $h-2$
singletons and three even blocks, take an intersecting family
$\mathcal V$ of $r$-sets on each of which $\max_i|v_i|\ge 22h$.
The same proof gives a coloring by $h+4$ names with demand
two everywhere and three on $\mathcal V$. Indeed the deviations
on every disjoint neighbor have maximum absolute value at least
$21h$, and there is a fixed block which is very negative on
all those neighbors. Neither circles nor the original palette
are needed for this assertion.

## Packing the circles

Here are details giving a positive constant fraction of all
orders with sufficient imbalance. Fix any available $m=2k-1$
points of the blocks outside $x,y$. The block counts on them
are $m_i=m/3+O(1)$. Divide $m$ cyclic positions into three
consecutive arcs of lengths $m_j$. Use a uniform random order.
Write $a_{ij}$ for the number of points of block $i$ in arc $j$.

Fix $D=400$. With probability bounded below by a positive
constant independent of $k$, all nine entries satisfy
$$
 \left|a_{ij}-m_i m_j/m-D\sqrt m(3[i=j]-1)\right|\le4\sqrt m .
$$
Indeed the indicated centers have the required margins.
Choose the four entries in the first two rows and columns
within $\sqrt m$ of their centers. The other errors are at
most $4\sqrt m$ and all entries are positive for large $m$.
There are $\Omega(m^2)$ tables. Each has probability
$$
           \frac{\prod_i m_i!\prod_j m_j!}
                {m!\prod_{ij}a_{ij}!}=\Theta_D(m^{-2}).
$$
This follows by Stirling's formula. The square-root factors
give $m^{-2}$, and in the exponential the linear terms of
the expansion at $m_i m_j/m$ cancel by the margins. The
quadratic remainders are bounded since the deviations are
$O_D(\sqrt m)$.

Conditional on such a table, with probability at least $1/2$
every prefix of every arc has the count of each block within
$20\sqrt m$ of linear interpolation. For an arc of length $l$,
let $S_j$ be the centered count in its first $j$ positions.
Sampling without replacement makes $S_j/(l-j)$ a martingale.
Through $\lfloor l/2\rfloor$ its terminal second moment is
at most $4/l$ by the hypergeometric variance bound. The
second-moment maximal inequality at $20\sqrt m/l$ gives
failure probability at most $1/100$. Use the reverse order
for the other half and sum over eighteen tests.

Each window of length $r$ occupies fractions $f_j$ of the arcs,
with $\sum f_j=3/2+O(1/m)$. At least one $f_i$ is zero or one
since only two arcs can be cut internally. The deviation in
block $i$ consequently equals
$$
             D\sqrt m(3f_i-\textstyle\sum_j f_j)+E,
            \qquad |E|\le 92\sqrt m+O(1).
$$
Here linear interpolation of the unshifted table gives
$m_i r/m$, within $O(1)$ of the original half size. The
table errors cost at most $12\sqrt m$, and even two arbitrary
prefix differences cost at most $80\sqrt m$. This proves
the required imbalance.

Finally for fixed window position its row is uniform on
$\binom mr$ possibilities before imposing imbalance. Around
any old center the ball of radius $30h$ in $\rho$ contains
$O_h(k^{30h})$ subsets. Comparing $O(k)$ new centers with
$O(k)$ old centers, the probability of interference with any
particular old circle is $O_h(k^{30h+2}/\binom mr)$. There
are $O_h(k^4)$ tests. Thus with $c'_h$ small enough in (2),
at each stage the total excluded probability is below the
constant lower bound just proved. Greedy selection gives all
the circles.
