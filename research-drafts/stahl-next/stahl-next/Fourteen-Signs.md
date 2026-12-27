# One change on twenty-eight points

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

**Every antipodal two-coloring of the fourteen-sets of 28 points
admits a shortest path from some set to its complement with only
one change of color.** Equivalently it admits a monochromatic
Johnson geodesic of length thirteen.

Consequently on $KG(28,13)$, for integers $q\ge1$, $0\le r<13$
and any nonnegative integer point weights $e_i$, the exact price
at demand $13q-r+\sum_{i\in S}e_i$ is
$$
                     28q-2r+\sum_i e_i .
$$
Indeed apply [the path equivalence](Cut-Paths.md#relation-to-instability-in-consensus)
and [the integral path inequality](Cut-Paths.md#an-integer-inequality-on-every-path)
with $u_i=q+e_i$. The upper bound uses $u_i-1$ stars at $i$
and the ordinary $(13-r)$-fold construction.

**In every rank $k\ge2$**, on $KG(2k+2,k)$ at demand
$d+e(S)$, $1\le d\le k$, the price is $W+2d+2$ for
$W=\sum_i e_i$ if $k\le13$ or the support has size at most 27.
Use [the previous result](Thirteen-Cubes.md#price-at-rank-twelve)
for smaller ranks. At larger ranks with at most 27 marked
points a saving gives [actual complementary palettes on the
smaller middle layer](Nine-Routes.md#the-median-components-carry-actual-palettes)
with $t=14$. [Equalizing](Nine-Routes.md#applying-the-bound)
gives $28s+2d+1$ names and Hamming distance at most $2s+1$
on each exchange. Equality requires that the two sizes sum to
the odd budget. Color by which half of the budget the size
lies in. The one-change path has total Hamming length at most
$28s+1$, impossible since its ends are complementary.
The ordinary $d$-fold construction and stars give equality.

The proof is computer-assisted. The two calculations meet at a
single statistic. A path of five exchanges can be priced from
above inside a small restriction. If there is no one-change
path, its **same** minimum cost can be priced from below by
asking what could happen at exchanges six through eight. The
two bounds retain a common function of the entire exchange
matrix around a vertex.

## The separation

Use the [clipped path cost](Thirteen-Signs.md#the-modified-cost)
$g^*$ and its distance-five mean $G_5^*$. Use exactly the
coefficients and exchange law of [the upper bound](Fourteen-Upper.md#the-bound).
Set
$$
        L=G_5^*-b_0-\sum_{i=1}^5 b_i p_i
                      -\sum_{\epsilon,a,b} U(\epsilon,a,b)D_{\epsilon ab}.
$$
The [integer upper check](Fourteen-Upper.md#integer-replay)
gives $L\le3/10^6$. We show that **if no one-change path exists**
then
$$
                          L\ge 2171597/10^{10}.                  \tag{1}
$$
This contradiction proves the theorem.

Here is the proof of (1). The [lower checker](fourteen_lower.py)
reads [integer coefficients](fourteen_lower.json) with divisor
$10^{14}$, in addition to the first and fifth lines of
[the upper coefficients](fourteen_cubes.txt). All identities and
positive matrices used by the checker are described below.
No numerical optimization is used in either replay.

## The row probabilities

Write $h$ for the binary coloring. Assume no one-change path
exists and use [the centered labels](Centered-Rows.md#four-labels-with-exact-complement-symmetry)
$f(X,Y)$ from that assumption. They agree with $g^*$ below
distance seven, satisfy $f(X,Y^c)=3-f(X,Y)$ and are symmetric
in $X,Y$. The following statistics are nonnegative.

* The seven odd spectral masses $\lambda_j$ of $(-1)^h$ sum
  to one. Write $Q_j(i)=1-2B_i(j;14)$ with the
  [usual multipliers](Twenty-Points.md#distance-averages-on-a-slice).
  Thus $p_i=\sum_j\lambda_j B_i(j;14)$.
* For a uniform thirteen-set $S$, color all fifteen extensions.
  Write $W_a$ for the probability that the minority has size
  $a$, $0\le a\le7$. Write $U(\epsilon,a,b)$ for the two
  clique counts at a uniform directed edge as in
  [the exchange test](Exchange-Flags.md#the-two-sampling-laws).
  Use a single variable for entries identified by symmetry or
  by reversing a changing edge.
* At $t=6,7$ choose $S,X$ uniformly subject to $|X-S|=t$ with
  $|X|=14$. Record the four counts $n$ of labels $f(X,Y)$
  for extensions $Y$ of $S$ using a point of $X-S$, and
  the four counts $l$ for the rest. Write $R_t(n,l)$ for
  the probability of the row. The two sides have sizes $t$
  and $15-t$ and distances $t-1$ and $t$ from $X$.
  The largest label used on the far side is at most one
  plus the least used on the near side. This gives 3,255
  and 3,336 rows respectively. Use the law of $(l^{\rm rev},n^{\rm rev})$
  from $t=7$ at $t=8$, by complementing $X$.

Here and below let
$\pi_N(a,r,x)=\binom ax\binom{N-a}{r-x}/\binom Nr$.
The [linear equations](fourteen_lower.py#L217-L270) use
the following facts.

1. The $W_a$ sum to one. In the edge law the first-degree
   marginal at $a$, for $\epsilon=0,1$ respectively, is
   $W_{\min(a,15-a)}(15-a)/15$ times $(14-a)/14,a/14$.
   Indeed choose the initial extension, then a distinct second
   extension. The mean disagreement on edges is
   $\sum_{a=0}^7 2a(15-a)W_a/210$. The disagreement at distance
   two is the $U$-mean of $x+y-2xy$, for $x=(a-\epsilon)/13$
   and $y=(b-\epsilon)/13$, by the first comparison
   in [(2) of the exchange test](Exchange-Flags.md#the-two-sampling-laws).
2. In a row write $a$ for the minority size by parity, $x$ for
   its count on the near side and $\sigma$ for $1$ if the odd
   labels are the minority, $-1$ otherwise. The joint mass
   at $a,x$ is $W_a\pi_{15}(a,t,x)$, since $X-S$ is uniform
   among the $t$-sets outside $S$. The parity classes are just
   the two extension colors.
3. Sampling a uniform spot from either side gives the label
   distribution at the corresponding distance. Use both
   descriptions at distance six, require equality and use
   their average. At distance seven the distribution is
   invariant under reversal. The odd mass on each sphere is
   $p_i$. In particular $G_5^*$ is the mean label on the near
   side at $t=6$.

## Matching two rows at one edge

Use the [common-edge coupling](Centered-Rows.md#coupling-the-rows-through-a-common-edge)
for $t=6,7$. At the first row take ordered spots $Y,Z$
near then far, or both far and distinct. At the row with
center $X^c$ and base $(Y\cup Z)^c$ use $Y^c,Z^c$. This
preserves the ordered labels $y,z$. In the first experiment
the second row is near then far at $t$. In the second it
is near then near at $t+1$.

Write $\epsilon=(y+z)\bmod 2$. For each row let $a$ count
extensions differing in color from the first spot, and $x$
count such extensions in the nearer part **after excluding
the two spots**. The two $a$'s and $\epsilon$ have joint
law $U$. Conditional on them the two $x$'s are independent
with probabilities $\pi_{13}(a-\epsilon,r,x)$. Both $r$'s
are $t-1$ for the first experiment. They are $t,t-1$ for
the second. This is where using the **same** law as in $L$
matters.

The [coupling code](fourteen_lower.py#L272-L343) uses only a
function of $a,x$ on each side. If both selected spots are
on one side of a row at parameter $t'$ or $\epsilon=0$,
put $x'=x+\epsilon$ for two near spots and $x'=x$ otherwise.
Use
$$
                     \frac{a-x'}{15-t'}-\frac{x'}{t'} .
$$
For a changing near-far edge use
$$
      \frac{u-v}{u+v},\qquad u=(t-x)(a-x),\qquad
                      v=x(15-t-a+x),
$$
using zero when the denominator vanishes. Multiply by four
and round to the nearest integer, ties to even.

For each $t$ and experiment introduce the joint probabilities
of the resulting two integers and $y,z$, indexed by $K$ in
the code. Retain only combinations possible in both row
marginals. The marginal on the two integers is the indicated
product mixture at each $\epsilon$. The marginal retaining
either integer **and both labels** comes by counting ordered
spots in its row. For near then far the two rows are
interchangeable by the involution giving the coupling, so
identify symmetric entries. Within each of these four groups
the retained probabilities sum to at most one. This completes
the description of the 10,005 probability coordinates.

## An additional pool of fifteen points

We give the positive matrices behind the [one-pool check](fourteen_lower.py#L346-L391).
Use [the aligned harmonic vectors](Harmonic-Rows.md#a-normalization-across-different-slices)
$v_d$, kernels $Z_d$ and dimensions $\ell_d$ on the fifteen
points outside $S$. Fix $S$ for now. For $t=1,6,7$ and a
$t$-set $A$ outside $S$ let
$$
   H_t(A)=\mathbb E[(-1)^{h(X)}\mid S,X-S=A],\qquad
   C_{t,d}=\mathbb E_A H_t(A)\sqrt{\ell_d}\,v_d(A).
$$
Let $B$ be the minority set of the extension colors, and $\tau$
the majority sign. At each $d=0,\ldots,7$ use the Gram matrix
averaged over $S$ of
$$
       (C_{t,d}:t\ge d),\qquad
       (\mathbf1_{\{|B|=a\}}\,\tau v_d(B):0\le a\le7).
$$
For $a<d$ take the latter vectors in fresh orthogonal directions,
unit before multiplying by the indicator and sign. The bottom
block is $\operatorname{diag}(W)$. The cross entry is zero for
$a<d$ and otherwise the row mean of
$$
              \mathbf1_{\{|B|=a\}}\,\sigma
                         \sqrt{\ell_d}\,Z_d(t,a;x).
$$
Indeed $\tau(-1)^{h(X)}=\sigma$. For $t=1$, $X$ itself
is the distinguished extension and $x=0,1$ have respective
weights $(15-a)/15,a/15$ with signs $+,-$.

For the upper block, use two independent choices given $S$
at parameters $t,s$. Their outside and inside intersection
sizes $u,v$ are independent with laws $\pi_{15}(t,s,u)$
and $\pi_{13}(14-t,14-s,v)$. Conditional on the two sizes
and averaging over $S$, the centers are uniform at distance
$14-u-v$. Thus the entry is
$$
       \ell_d\,\mathbb E_{u,v} Z_d(t,s;u)
                         \sum_j\lambda_j Q_j(14-u-v).
$$
In particular all eight matrices are given by the row variables.

There is one further square. At $t=7$, condition on $S,A$.
For the score $w=w(a,x)$ in the certificate, both $w$ and
$\tau$ are fixed by this conditioning. Hence
$$
 \mathbb E(2w\sigma-w^2)\ \le\ \mathbb E H_7(A)^2
    = \sum_{k=0}^6\frac{\binom7k\binom6k}{\binom{13}7}
                             \sum_j\lambda_j Q_j(k).
$$
For the equality choose two independent seven-sets inside
$S$, keeping $A$ fixed, and average over the conditioning.
This proves the inequality used with the nonnegative
multiplier `mark`.

## Two pools of fourteen points

Use [the two-pool expansion](Harmonic-Rows.md#two-pools)
at a uniform center $Y$ and variable $X$. The pools are $Y$
and its complement. Use label functions $1,p,a,c$ in that order,
indexed by $k=0,1,2,3$. The value at a label $y$ is $(-1)$
to the number of common one-bits of $k,y$. Thus $p=(-1)^f$.
Write $M_{de}$ for the averaged Gram matrix of the coefficients
at ordered bidegree $(d,e)$, now using the kernels on fourteen
points. Use $d\le e$ and
$$
                   N_{de}=(1+\mathbf1_{d\ne e})M_{de}
$$
since $M_{de}=M_{ed}$. There are 36 positive matrices. Retain
the following indices $(r,k)$ at distance $r$.

* The constant once, indexed by $(5,0)$, when $d=e=0$.
* The three other functions at $r=5,6,7$ with $r\ge e$.
  At $r=7$ retain $p,a$ only for odd $d+e$ and $c$ only
  for even $d+e$. All omitted rows on that sphere vanish
  by the complement rule.
* The sign $p$ at $\max(1,e)\le r\le4$.

For distances $r,s$ and intersection sizes $i,j$ in the two
pools, the multiplier of $N_{de}$ in the moment expansion is
$$
          \tfrac12\big(Z_d(r,s;i)Z_e(r,s;j)+Z_e(r,s;i)Z_d(r,s;j)\big).
$$
The checker uses the following identities.

1. [Sign entries](fourteen_lower.py#L445-L463) follow by orthogonal
   projection of $\sum_u\lambda_u Q_u(r+s-i-j)$, using
   independent intersection sizes with law $\pi_{14}(r,s,\cdot)$.
   To obtain $M_{de}$, integrate against the product of the
   two kernels and multiply by $\ell_d\ell_e$. A constant
   against a sign at $s$ gives the mean sign
   $\sum_u\lambda_u Q_u(s)$ at degree zero.
2. [Row entries](fourteen_lower.py#L466-L511) use three
   choices of the two spots. One spot used twice on sphere
   $r$ gives $(i,j)=(r,r)$. Two distinct spots on that side
   give $(r-1,r)$ up to order. A near and a far spot of the
   row at $r+1$ give $(r,r)$ for spheres $r,r+1$.
   In all cases uniform sampling follows by permutation
   symmetry. For the two descriptions of sphere six use the
   average, also for two distinct spots on it. Compute the
   products of label functions by sampling from the counts.
3. [Changing the center](Harmonic-Rows.md#changing-the-center)
   equates the $a,p$ moment at $r,s;i,j$ with the $c,p$
   moment at $r,r+s-i-j;r-j,r-i$. Swapping the last two
   indices does not affect the answer. The [code](fourteen_lower.py#L514-L537)
   complements the second argument of a parity sign at a
   distance $t>7$, negating it and replacing the two overlaps
   by their complements within the $r$-sets. At zero distance
   use the constant. The cutoff in the code selects whole
   identities. All terms of a selected identity are retained.

## Keeping both orientations of the exchange matrix

Use the [exchange moments](Harmonic-Rows.md#the-exchange-matrix)
$V^d_e$ for $d=0,1$ and $0\le e\le4$. At a uniform row of
the exchange matrix let $b$ be the number of changes. Write
$P_b=W_{\min(b,15-b)}(15-b)/15$ for its probability. For each
$e$ keep $e\le b\le14-e$. To evaluate a profile at sphere $r$,
sample an extension $Y$ with label $y$ and count the extensions
with parity opposite to $y$. All such extensions give $b$,
and the nearer ones give the overlap $i$ with $X-Y$.
Average the label function times
$$
              \mathbf1_{\{\text{count}=b\}}\sqrt{\ell_e}\,Z_e(b,r;i)
$$
separately with $Y$ a nearer extension at parameter $r+1$
or a farther one at $r$. Write these means as $A,B$. By
conditioning on the chosen departing point, as in the
exchange moment proof,
$$
   V^0_e=\frac{(14-r)A+rB}{14},\qquad
   V^1_e=\frac{\sqrt{r(14-r)}}{14}(B-A).
$$
The [profile equations](fourteen_lower.py#L552-L604) use these
at $r=6,7$. At $r=5$ use only
$A=V^0_e-\sqrt{r/(14-r)}V^1_e$, since only that side is
available. The constant has no degree-one part.

For $e=2,3,4$ impose the [joint positive matrix](Harmonic-Rows.md#the-exchange-matrix)
with diagonal blocks $M_{0e},M_{1e},\operatorname{diag}(P_b)$
and off-diagonal blocks $0,V^0_e,\sqrt{13}V^1_e$.
For $d,e\in\{0,1\}$ use the stronger
[two-orientation theorem](Exchange-Flags.md#coupling-the-two-orientations).
Its mixed block $T_{de}$ is computed directly from $U$.
Write $H=H^0_0$, $G=H^0_1$, and $H^1_e=\operatorname{diag}(P_b)-H^0_e$
on the indicated ranges. Use the full matrix (6) of that
theorem at $(1,0)$. For $d=e$ the last two groups can be
added and subtracted. With $H'=H^d_d$ and $R=13^{d/2}V^d_d$
this gives the two positive matrices
$$
             H'-T_{dd},\qquad
                 \begin{pmatrix} M_{dd} & R\\
                             R^\top & (H'+T_{dd})/2 \end{pmatrix}.
$$
These eight additional matrices enter [the final squares](fourteen_lower.py#L645-L691).
For all four ordered choices $d,e\le1$ the
[sign-column identity](fourteen_lower.py#L607-L616)
uses the coefficients (7) of the same theorem. Here
$H,G$ are auxiliary Gram entries. We do not need their
further expression through the law of two entire rows.

## How the certificate adds up

The checker starts from the linear expression $L$. For each
scalar equation $A=b$ it adds a signed multiple of $A-b$,
retaining the constant separately. For each positive matrix
$F$ it subtracts $\langle B,F\rangle=\operatorname{tr}(BF)$
with a positive definite rational matrix $B$. This can only
decrease the expression. The same is true for the additional
scalar square. The certificate groups are as follows.

| Group | Use |
|---|---|
| `lp` | Row equations and four couplings, using minus the given price |
| `one`, `mark`, `score` | Eight matrices on fifteen points and the scalar square |
| `two` | The 36 harmonic matrices $N$ |
| `match` | Sign, row and profile equations, using the observed side minus the auxiliary side |
| `swap`, `beta` | Change of center and sign-column equations |
| `extra` | Eight matrices involving the exchange profiles |

Only the normalizations of $\lambda$ and $W$ contribute to
the constant, the sum of the first two `lp` prices.
The checker proves positive definiteness by integer
fraction-free elimination with strictly positive pivots.
All scalar coefficients are enclosed using integer endpoints
in units of $10^{-30}$, including square roots by integer
square root. The input numbers are exact rationals.
The finite sums defining the tests are evaluated with outward
rounding. Neither an eigenvalue tolerance nor a floating-point
residual is used.

For each of the probability groups $\lambda,W,U,R_6,R_7$
and the four couplings, subtract the greatest negative part
of a coefficient. For all remaining entries subtract the sum
of absolute bounds on their coefficients, with an extra factor
of two for $N_{de}$ when $d\ne e$. Indeed each $M$ entry is
bounded by one by Parseval and Cauchy–Schwarz. Each profile is
also bounded by one by its Gram matrix, as are entries of $H,G$
and probabilities $P_b$. This proves a lower bound on $L$.
The final integer comparison gives (1).

## Replay

Run the [upper calculation](Fourteen-Upper.md#integer-replay)
and then, with assertions enabled, run the following from this
directory. The lower replay uses only the Python standard library.

~~~sh
leancap-run python3 -B fourteen_lower.py
# positive definite matrices: 52
# row variables: 10005
# losses in units of 10^-10
# lower, rounded down in the same units: 2171597
~~~

The nine probability-group losses, each rounded up separately
in those units, sum to 489. For $N,P,V,H,G$ the corresponding
bounds are $1$, $514567$, $1$, $77583$ and $20775$. The checker uses the
unrounded intervals for the final inequality.
