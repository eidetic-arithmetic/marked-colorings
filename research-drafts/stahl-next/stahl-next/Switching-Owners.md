# Many moving errors in an antipodal palette

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Sharpness of three estimates

The entropy bound for accurate owners can be sharp even for a
palette with one unit of excess. The same example realizes the
first moment scale for assigning projected square circulations.

For all sufficiently large $m$ there are $2m+1$ binary labels on
the $m$-sets of $2m$ points, opposite at complements, at edge
Hamming distance at most three. There is a paid set $P$ of size
$H\sim\sqrt{m/\log m}$ with $H$ even. Designate one label per
point outside $P$, compared to the positive point sign. We have
the following properties with absolute constants.

* Each designated label has error at most $m^{-1/4}$. Their
  total mean error is $\asymp H$, of order
  [the small-error bound](Concentrated-Owners.md#the-reduction).
* Fix **any** half of $P$ and consider the free slice of $n$-sets
  on the remaining $2n=2m-H$ points. Take $F$ to be the $H+1$
  undesignated labels. In
  [the free-square notation](Free-Squares.md#good-and-bad-edges)
  we have $Q\asymp H$ and $\mathbb E B\asymp H$. Thus many errors
  actually change at their own moving points, and many bad
  directions move $F$.
* On this free slice take two slots, sampling each raw label of
  $F$ independently in each slot with probability $p$, for
  $0<p\le1/H$. Write $A,B_0$ for the two parities and take
  the integer reading
  $$
        a(x,y)=(A(y)-A(x))\mathbf1_{\{B_0(x)=B_0(y)=0\}}.
  $$
  One can use independent common complement coins and ignore
  samples with repeats as in [the integer proof](Complemented-Slots.md#sampling-and-expansion).
  For **every** assignment of its circulation to corners of
  matched squares, the mean Euclidean norm of assigned charges
  at a uniform corner is
  $$
                          \gtrsim p^2 H\sqrt n .                 \tag{1}
  $$
  The same holds after the usual cutoff. In particular for
  $1\le\Lambda=p\sqrt n\le\sqrt n/H$ this realizes order
  $\Lambda^2/\sqrt{\log n}$ in the first moment estimate for
  $C$ in (5) of [the two-moment proof](Complemented-Slots.md#two-moments-of-the-cofill-error).

The obstruction concerns the free-square **assignment**. It
gives no lower bound of this size for the error after integrating
the reading. The excess here is only one.

## Construction

Use signs $\epsilon_i$ for point membership. Choose an odd size
$d=m/2+O(1)$ and a set $S$ of $d$ free points. Take
$J=\lfloor m^{1/3}\rfloor$. Index $JH=o(m)$ more distinct free
points by $i(j,r)$ for $1\le j\le J$, $1\le r\le H$. Call the
other free points outside $S$ ordinary. Index the paid points by
$p_r$, $1\le r\le H$.

Use scores
$$
      U_j=\sum_{u\in S}w_{ju}\epsilon_u\quad(1\le j\le J),
          \qquad U_0=\sum_{u\in S}\epsilon_u ,
$$
where the $w_{ju}$ are signs. For a unique largest $|U_j|$
among $1\le j\le J$, call its index the branch and let $G$
be its gap over the runner up. Take
$$
 \begin{split}
     a_*&=\sqrt{(3/5)d\log m},\qquad R\in\{0,\ldots,23\},\\
     b&=\min(G, |U_j|-a_*, |U_0|),\\
     h&=\min\left(3H,\left\lfloor (b-R)_+/8\right\rfloor\right).
 \end{split}
$$
For a tie at the top set $h=0$. Use $\sigma=\operatorname{sgn}U_j$
when $h>0$. All the scores are odd.

At height zero take the $2m$ positive point signs and the extra
label $\operatorname{sgn}U_0$. Call the point labels of $i(j,r)$
and $p_r$ respectively $f_{jr}$ and $g_r$. When the branch is
$j$, perform the following changes up to and including stage $h$.
For each successive $r$ use three stages.
$$
\begin{array}{c|c}
 3r-2 & f_{jr}\gets\sigma\\
 3r-1 & g_r\gets\sigma\\
 3r   & g_r\gets\epsilon_{i(j,r)}
\end{array}
$$
Thus an active point can pass its membership sign from a
designated label to a paid label through intermediate stages
where the sign is unused. The signs used as point readings at
any single stage all have distinct points.

All labels are opposite at complements. Each score changes by
at most four on a Johnson edge. When the branch stays fixed,
the gap changes by at most eight and heights differ by at most
one. If a branch loses its lead on a step, its original gap
was at most eight. Two distinct branches cannot have positive
height at the respective endpoints, since that would require
their absolute scores to reverse order by at least sixteen.
The branch sign is stable whenever either endpoint has positive
height in the same branch, since there $|U_j|>a_*$. Thus the
two lists of point readings differ by at most one stage, using
the same sign for all replacements. Comparing first at one
fixed stage costs at most two by distinctness of the points,
and changing stage costs at most one. If the extra label changes,
both $|U_0|$ values are at most four and both heights are zero.
This proves the edge bound.

On the full layer and on the free slice the signs on $S$ have
density at most an absolute constant relative to independent
fair signs. Indeed conditioning independent signs to balance
on the full ground or free ground costs this factor on $S$ by
central binomial estimates on the other points. Thus for every
choice of weights,
$$
       \Pr(f_{jr}\ne\epsilon_{i(j,r)})\le
       \Pr(|U_j|\ge a_*)\le C e^{-a_*^2/(2d)}
                      =C m^{-3/10}\le m^{-1/4}.
$$
At most $H$ designated labels ever err at a vertex. This gives
the upper bounds for their total error and for $\mathbb E B$
by (1) of [the edge count](Free-Squares.md#good-and-bad-edges).
In particular the cutoff at $\sqrt n$ is identically one.

## A set of corners of positive density

We choose signs $w_{ju}$ and an offset $R$ so that a uniform
matching and free transversal have the following properties
with probability at least an absolute constant.

1. The top branch $j$ is unique, and $h=3r$ with
   $H/20\le r\le H/4$. The sign at $i(j,r)$ is $-\sigma$.
2. At least $c n$ matched exchanges on $S$ keep the branch
   and both signs $\sigma,\operatorname{sgn}U_0$ fixed and
   lower $h$ by one.
3. At least $c H$ indices $v<r$ have $i(j,v)$ matched to an
   ordinary point.

Here and below $c>0$ may decrease by absolute factors.
To see this, choose $w_{ju}$ independently and uniformly, and
$R$ independently uniform on its 24 values. First choose the
free set $x$ uniformly. Its signs on $S$ satisfy
$6H\le |U_0|\le m^{3/4}$ with probability $1-o(1)$ by the
density bound, the maximal binomial mass and a tail bound.
Conditional on these signs, the $U_j$ are independent sums of
$d$ uniform signs.

We give the elementary order statistic estimate used here.
For $Z$ a sum of $d$ fair signs there exists
$t\sim\sqrt{2d\log J}$ with
$\Pr(|Z|\ge t)\asymp1/J$. Moreover both intervals
$[t+2H,t+3H]$ and $[t-H,t)$ have probability $\asymp1/J$
for $|Z|$, and the tail above $t-H$ has probability $O(1/J)$.
Indeed for $z\asymp\sqrt{d\log J}$ of the right parity the
point mass is
$\asymp d^{-1/2}\exp(-z^2/(2d))$ by Stirling, since
$z^4/d^3=o(1)$. The tail from $z$ is comparable to $d/z$
times this mass. Sum the next $\asymp d/z$ terms for the lower
bound, and use the successive ratio $(d-z)/(d+z+2)$ for the
upper bound. Taking the first such parity threshold with tail
at most $1/J$ gives the assertion since consecutive tails are
comparable and $H\asymp d/t$. Moving by $O(H)$ preserves the
order of the point masses, proving also the interval estimates.

With probability bounded below, one branch lies in the upper
interval, one in the lower interval, and all others below
$t-H$. This follows by multiplying the respective probabilities
and summing over the $J(J-1)$ ordered choices. The gap lies in
$[2H,4H]$ and $|U_j|-a_*\gg H$ with ratio tending to infinity
since $2\log J\sim(2/3)\log m$. Hence $b=G$, still true after
one swap. With probability $1/3$ over $R$, the resulting
height is divisible by three, and $r=h/3$ lies in the stated
range for large $m$.

For any ordered pair of branches, among points of each sign
in $S$ all four sign pairs of their weights occur at least
$c m$ times except with probability exponentially small in
$m$. This follows by binomial concentration conditional on
the signs on $S$, whose counts are both $\asymp m$, and
a union bound over branches. Thus there are $c m$ choices
of a point to drop and $c m$ choices of a point to add such
that any of the resulting exchanges lowers the top absolute
score by four and raises the second by four. Use weights
agreeing with the top sign and opposed to the second sign
at the dropped point, and the reverse at the added point.
The gap decreases by exactly eight since no other competitor
can rise by more than four. These exchanges satisfy item 2
before restricting to the matching.

The signs outside $S$ are uniform subject to the remaining
count. Thus the sign at $i(j,r)$ is $-\sigma$ with probability
at least $1/3$. At least $c m$ ordinary points of each sign
are available regardless of the signs at the indexed points,
since $JH=o(m)$. After the free set is fixed the matching is
a uniform bijection between the two halves. The two sets of
score points just obtained have at least $c n$ matched pairs
with probability tending to one. Also use the larger sign
group among the $i(j,v)$ with $v<r$ against ordinary points
of the other sign. This gives at least $cH$ pairs with
probability tending to one. Both statements follow from
hypergeometric sampling with diverging mean and variance
at most the mean. This proves the three properties by
averaging, fixing one choice of weights and offset. No part
of this choice uses the signs on the paid points.

## Two transverse changes

At a corner with these properties, each exchange of item 3
changes the error of its moving owner $i(j,v)$, since $f_{jv}$
stays $\sigma$. Its sole change of $F$ is the bit $g_v$. Thus
$B\ge cH$ and the lower bound on $Q$ on the free slice follows
from $\mathbb E B\le4Q$. The full-layer mean designated error
is at least a constant times its free mean. Indeed this count
depends only on signs on the fixed set of $d+JH$ points
$S\cup\{i(j,v)\}$, where the free law has bounded density
relative to the full law. As in [the balancing proof](Paid-Slices.md#balancing-without-a-large-density-change)
the ratio of the two probabilities of a pattern is maximal
at a most balanced pattern by successive binomial ratios,
and bounded there by the central binomial estimates.

Each exchange of item 2 is good. Its only change of $F$ is
$g_r$ from $-\sigma$ to $\sigma$. Combine any one of these
exchanges with one of item 3. The latter leaves the scores
unchanged and the former keeps $g_v$ at its final stage
since $v<r$. Thus throughout the square $F$ traces an
alternating square of the two labels $g_v,g_r$.

For a given $v$ require that just $g_v$ is sampled in the
first slot and just $g_r$ in the second, with no other
labels sampled. This has probability $p^2(1-p)^{2H}\gtrsim p^2$.
On this event all these squares for $v$ have circulation of
absolute value one, since exactly one of the two toggles of
the first bit occurs with the second bit zero, also after
any common complements.

To bound the cost for arbitrary assignments, fix a matching and
sample. Retain all the above unit squares arising at any corner
on the indicated sampling event. There are at most $n$ retained
squares incident to any one vertex. In fact if any are retained,
the sample fixes $v$ and $r$, and each of the four vertices
of such a square has the same unique top branch $j$. Hence at
a given vertex one direction is fixed, namely the matched
pair containing $i(j,v)$. This proves the incidence bound.
By Cauchy–Schwarz at each vertex the sum over the cube of the
Euclidean norms of assigned charges is at least the number of
retained squares divided by $\sqrt n$. Each requires absolute
charges summing to at least one. The expected number of retained
squares is at least $c 2^n H n p^2$ by the three properties,
allowing for at most four counts per square. Dividing by
$2^n\sqrt n$ proves (1).
