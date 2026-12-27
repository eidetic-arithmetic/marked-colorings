# Masking a good change that predicts a rare moving error

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Application to marked prices](Half-Log-Range.md)

## Parameters and restriction

Fix $1/3<\gamma<1/2$ and choose constants satisfying
$$
   6\gamma-2<\alpha<2-2\gamma,\qquad
   \gamma<\beta<\beta'<1-\alpha/2.
$$
Start with $N=2ms+\Delta$ binary labels opposite at complements
on the middle layer of $2m$ points, with edge distance at most
$2s+1$, integer $s\ge0$ and $\Delta\ge0$.
Use the [adaptive restriction](Adaptive-Slices.md#result)
with $\delta=1/4$ and the following slight strengthening. On
the resulting $2n$ free points put
$$
     L=\log n,\quad \rho=L^{-1/2},\quad
     t=\rho^\alpha,\quad h=\exp(-L^{\beta'}).
$$
We keep all designated labels, and only a list $F$ of the
other labels. We can arrange the following.

1. If $u_a(x)$ counts errors at the point $a$ and
   $q_a=\mathbb E u_a$, then
   $$
                \sum_{a:q_a>m^{-1/32}}q_a
                              \le m^{1/2-1/64}.                 \tag{1}
   $$
   For $U=\sum_a u_a$ we have $\|U\|_q\ll_q\rho\sqrt n$
   for every fixed $q\ge1$, as in the adaptive argument.
2. We have $M=|F|\ll\sqrt n\exp(L^\beta)$. If
   $\Delta\ge4\rho^\gamma\sqrt n$, then for every fixed $A>0$
   $$
         \Pr_x\{D_F(x,-x)<2\rho^\gamma\sqrt n\}
                                    \ll_A L^{-A}.              \tag{2}
   $$

For (1) in the [adaptive removal algorithm](Adaptive-Slices.md#finding-a-slice-with-few-inaccurate-designations)
let $H$ now be the **mass** $\sum_{a:q_a>\eta}q_a$
at the current stage, with $\eta=m^{-1/32}$. Stop when
$H\le m^{1/2-1/64}$. Otherwise remove the indicated points
with the same padding. There are at most $H/\eta$ such points
and the error removed is $H$, so the bounds in that proof
apply with $\mathbb E\sum H=O(\sqrt m)$ over the moves,
including an attempted final move. Exhaustion costs at most
$O(\sqrt m/(R m^{1/2-1/64}))=o(1)$ for $R=\lceil m^{1/16}\rceil$.
The size and accumulated loss bounds are unchanged.
In the [moment calculation](Adaptive-Slices.md#incoming-errors-and-tails)
only the sum of the error probabilities above $\eta$ is needed
in (12) there. This sum is at most the left side of (1).

To see the second assertion, let $F_0$ be the whole list of
additional labels before its reduction. The expected distance
on $F_0$ at independent uniform free halves is $O(\sqrt n)$.
In fact at distance $k$ the full distance is at most $2sk$
plus the least parity cost, with mean $O(\sqrt n)$ for that
cost by [the sphere estimate](Adaptive-Slices.md#two-sampling-facts).
The designated labels account for at least $2sk$ minus the
errors at the two endpoints. Thus the sum of the minority
probabilities of $F_0$ is $O(\sqrt n)$. Keep in $F$ just the
labels of minority probability greater than $\exp(-L^\beta)$.
The asserted size bound follows.

Write $V(x)$ for the number of discarded labels differing from
their respective majority bits. We have, for every fixed $q$,
$$
                \|U+V\|_q\ll_q\sqrt n\, L^{-\beta/2}.           \tag{3}
$$
Indeed include these indicators in the binary error list for
[the same moment calculation](Adaptive-Slices.md#incoming-errors-and-tails).
They attract no moving charges. Inequality (10) there is still
valid, since their distance also contributes to the full
distance, and their changes never enter the moving losses
or gains. The starting mean is $O(\sqrt n)$. In the overlap
bound (12) use $\exp(-L^\beta)$ in place of $\eta$, since (1)
controls the total mass of designated errors above even the
old, smaller threshold. Take $p=C_0/L^\beta$ for the first
moment and $p=C_1\log(e/a)/L^\beta$ for a tail of probability
$a\ge \exp(-\kappa_q L^\beta)$. Equations (7),(11),(14) there
then give exactly the same weak norm recurrence with
$\sqrt{n/L^\beta}$ in place of $\sqrt{n/\log n}$. The smaller
tail is covered by the coarse moment exactly as there.
This proves (3). The dropped distance is at most $V(x)+V(-x)$.
Since $\beta>\gamma$, (2) follows from (3) at a sufficiently
large fixed moment and (1) of
[the adaptive restriction](Adaptive-Slices.md#result), whose
mean endpoint loss is $O(m^{13/32})$.

## Rare directions on the matching cube

Choose a uniform matching and a uniform transversal $x$ on the
free layer. Write $x^i$ for the flip of pair $i$. Call a direction
bad when its number $t_i(x)$ of changes of designated errors
at its moving points is positive, good otherwise. As usual
$d_i(x)$ denotes the number of changes of $F$,
$B=\sum_{i\text{ bad}}d_i$ and $T=\sum_i t_i$. Thus $d_i\le1$
on good edges, $d_i\le 2t_i$ on bad edges and
$$
           \|B\|_2+\|T\|_2\ll \rho\sqrt n                         \tag{4}
$$
by [the incoming error count](Adaptive-Slices.md#the-second-moment-on-moving-directions).
For a fixed matching set $\mu_i=\Pr_x(t_i>0)$. There is an
absolute $c>0$ with
$$
        \mathbb E\sum_{i:\mu_i>n^{-c}} t_i(x)
                                    \ll n^{1/2-c}.             \tag{5}
$$
Here and below $\mathbb E$ includes the matching unless indicated
otherwise.

To prove (5), use $t_i(x)\le\sum_{a\in i}(u_a(x)+u_a(x^i))$.
Since $\mu_i$ depends only on the matching it suffices to count
the outgoing terms. Points of high $q_a$ in (1) have the required
total bound, and there are at most $m^{1/2+1/64}$ of them.
Condition on $x$ first. The probability a fixed point has a
high partner is $O(m^{-1/2+1/64})$, so the outgoing errors
at their partners also cost little in expectation.

For two low points $a,b$, condition on the chosen $x$ and
the matching edge $ab$. The remaining matching is uniform
between the remaining halves. An independent transversal of
the resulting matching has probability $O(m^{-c_0})$ of an
error at $a$ or $b$, uniformly in $x$, for an absolute
$c_0>0$. Indeed condition on its choice in $ab$. On the
remaining full layer the probability of such an error is
$O(m^{-1/32})$ by the bounded cost of fixing two memberships.
Use the [conditional second transversal estimate](Concentrated-Owners.md#small-sets-in-the-matched-cubes)
on the other $n-1$ pairs, which bounds the probability of
an event of measure $q$ by $O(q^{1/50})$ for **every**
first transversal. The same applies after flipping $ab$.
This bounds $\mathbb E[\mu_i\mid x,ab]$ by $O(m^{-c_0})$.
Markov and the bound on $\mathbb E U$ now give (5) for
sufficiently small $c$.

Use $|\nabla f|=(\sum_j|f(x)-f(x^j)|^2)^{1/2}$ on this cube.
The fields $t_i$ satisfy
$$
                       \mathbb E\sum_i|\nabla t_i|\ll\sqrt n .   \tag{6}
$$
Indeed let $v_{ij}(x)$ be the count of errors owned in pair
$i$ that change on step $j$. Then
$|t_i(x)-t_i(x^j)|\le v_{ij}(x)+v_{ij}(x^i)$ by comparing
the two pairs of endpoints. It suffices to sum the row norms
of $v$ at $x$ in expectation, since each translated row has
the same expected norm. Bad columns cost at most their total
mass $\le3T$. Good columns give at most one hidden change,
and grouping by its owner pair has sum of square roots no
larger than grouping by its label. Apply the
[hidden exchange array estimate](Free-Squares.md#good-and-bad-edges).

## Scores for masking labels

Let $g_d(x)$ be the square root of the number of good directions
changing label $d$ of $F$. We may replace all these functions
by zero at the exponentially exceptional vertices where
$\sum_d g_d>C\sqrt n$ in
[the exchange array bound](Free-Squares.md#good-and-bad-edges).
We will charge any assigned square at such a vertex separately,
using that there are at most $n^2$ incident squares. Thus
$$
                         \sum_d g_d(x)\le C\sqrt n .             \tag{7}
$$
The goal is to suppress a label $d$ at $x$ when seeing its good
changes predicts the same rare bad directions at another nearby
point of the cube. Scores will be computed before sampling.

Write $Q_u$ for cube noise at correlation $u$, and put
$v=1-t$, $G=h^{20}$. We construct nonnegative scores $S_d$,
depending only on the matching and the corner, such that
$$
          \sum_d(S_d+|\nabla S_d|)\le h^{12}\sqrt n              \tag{8}
$$
pointwise for large $n$.

We use the following bound on a nonnegative cube function
$f\le n^3$, with $0<u<1$.
$$
         |\nabla Q_u f|\le
           \frac{C\sqrt L}{1-u}(Q_u f+n^{-30}).                 \tag{9}
$$
For fixed $x$ the coordinates of $y$ in the noise average
are independent. By the [noise differentiation identity](Free-Squares.md#a-directional-cofill-with-two-norms),
for any unit vector the corresponding linear combination of
the differences has the form $\mathbb E_{y\mid x}[\xi f(y)]$,
where $\xi$ is a centered sum of independent terms with
sum of squared ranges $O((1-u)^{-2})$. The exponential tail
bound for such a sum, truncated at $C\sqrt L/(1-u)$ with $C$
large, proves (9). Also the ratio of values of $Q_u f$ at
adjacent vertices, where nonzero, is at most $2/(1-u)$ by
the ratio of the kernels.

First approximate the bad counts by smooth weights. Set
$$
   a_i=Q_{1-h}\min(t_i,n),\qquad
   w_i=\frac{a_i}{\max(1,h\sum_j a_j/\sqrt n)} .
$$
Then
$$
 \sum_i w_i\le\sqrt n/h,\qquad
 \mathbb E\sum_i|t_i-w_i|\ll h^{1/2}\sqrt n,\qquad
 \sum_i|\nabla w_i|\le h^{-4}\sqrt n.                            \tag{10}
$$
For the middle estimate, clipping costs at most
$\mathbb E T^2/n$, and smoothing at most
$C\sqrt h\,\mathbb E\sum_i|\nabla t_i|$ by (4) of the
[cube noise calculation](Gaussian-Collision.md#an-approximate-potential-on-the-cube).
The last rescaling costs at most
$h\mathbb E(\sum a_i)^2/\sqrt n$ by the second moment, which
is bounded using (4) and Jensen. For the gradient, (9) applied
to $a_i$ and their sum as noise averages bounds their gradients
by $C\sqrt L/h$ times the corresponding values plus the
negligible term in (9). Dividing by the common denominator
costs at most a further factor $2/h$ in the difference estimate,
by the neighbor ratio. Explicitly, for $f/g$ with $g>0$,
$$
 |\nabla(f/g)|(x)\le
 \max_j\frac{g(x)}{g(x^j)}
 \left(\frac{|\nabla f|(x)}{g(x)}
             +\frac{f(x)}{g(x)}\frac{|\nabla g|(x)}{g(x)}\right).
$$
Use this with the displayed denominator, whose relative
gradient is $O(\sqrt L/h)$, and sum over $i$.

Take dyadic $a=1,2,4,\ldots\le n$ and write
$$
 \tau_{ia}=\mathbf1_{\{a\le t_i<2a\}},\quad
 H_{iad}=\frac{Q_{v^2}(\tau_{ia}g_d)}
                {\max(1,Q_{v^2}\tau_{ia}/G)} .
$$
By (7) we have $\sum_d H_{iad}\ll G\sqrt n$. We also have
$\sum_d|\nabla H_{iad}|\le L^{C_1}G\sqrt n$ for an absolute
constant $C_1$. Indeed use (9) at $v^2$ and the last quotient
estimate. The denominator has relative gradient at most
$O(\sqrt L/t)$ and neighbor ratio at most $2/t$. The additive
errors cost only a polynomial in $L$ times $M n^{-30}$
or $n^{-30}/G$, negligible since $M\le n$ and $1/G=n^{o(1)}$.

Let $\psi_a$ be zero outside $[a/4,4a]$, equal to $a$ on
$[a/2,3a]$ and linearly interpolated elsewhere. Put
$$
               S_d(x)=n^{-1/2}\sum_{i,a}\psi_a(w_i)H_{iad}.
$$
For each $a$, $\psi_a(w)\le4w$ and its Lipschitz constant is
at most four. In estimating the gradient of a product, the
neighbor value of $H_{iad}$ is at most a polynomial in $L$
times its present value by the kernel ratio. Thus (10), the
two bounds on $H$ and the $O(L)$ scales prove (8), since
$G=h^{20}$.

### Bad counts excluded from prediction

Call a bad incidence $(x,i)$ exceptional if any of the following
holds.

* $\mu_i>n^{-c}$ or $t_i>n$.
* $|t_i-w_i|>t_i/2$.
* For the dyadic interval $a\le t_i<2a$ we have
  $Q_{v^2}\tau_{ia}(x)>G$.

Then
$$
      \mathbb E\sum_{i\text{ exceptional}}t_i\ll h^{1/2}\sqrt n. \tag{11}
$$
The first two lines use (5), (4), (10). For the last condition
keep only $\mu_i\le n^{-c}$. On each such matching and $i$,
by cube hypercontractivity
$$
  \mathbb E_x\tau_{ia} Q_{v^2}\tau_{ia}
       =\|Q_v\tau_{ia}\|_2^2
       \le(\mathbb E_x\tau_{ia})^{2/(1+v^2)}
       \le e^{-c' tL}\mathbb E_x\tau_{ia}.
$$
Markov, multiplication by $2a$ and summation give a cost
$O(G^{-1}e^{-c'tL}\mathbb E T)$, negligible because
$tL=L^{1-\alpha/2}$ and $\beta'<1-\alpha/2$.

In particular for any retained label $d$ with $S_d(x)\le2h^4$,
$$
 \sum_{\substack{i\text{ bad, not exceptional}\\ a\le t_i<2a}}
            t_i(x)Q_{v^2}(\tau_{ia}g_d)(x)
                         \le 4h^4\sqrt n .                     \tag{12}
$$
The summation includes the associated dyadic $a$. Indeed at
such entries the denominator of $H$ is one and
$\psi_a(w_i)=a\ge t_i/2$.

## Independent thresholds and parity samples

Give each label $d$ a fixed slot, and sample each label independently
with probability $p=\Lambda/\sqrt n$, $1\le\Lambda\le\rho^{-1}$.
Independently choose a uniform threshold in $[h^4,2h^4]$ per
label. Mask the label at $x$ by replacing its bit by zero if
its score exceeds its threshold. Write $F^*$ for the resulting
whole list, before sampling. By (8) at most $h^8\sqrt n$ labels
are masked at any vertex. The observed pattern in any sublist of
slots consists of the parities of the sampled masked bits in those
slots. Slot sets with no common slots have independent randomness.
Here $H$ in a sample average denotes both the thresholds and
the sampled labels.

A sampled label is a **marker** on an edge when its mask
status changes there, whether or not the observed bit changes.
The conditional mean norm of the indicators of edges with
markers at $x$ is bounded pointwise by $h^7$. In fact for each
$d$ the mean norm over its threshold of its mask changes is at
most $C\sqrt L\,|\nabla S_d|/h^4$. To see this take the absolute
differences from $x$ in decreasing order $b_1,\ldots,b_n$.
Integrating the square root of the number exceeding the distance
of the threshold from $S_d(x)$ costs at most
$2\sum_j b_j(\sqrt j-\sqrt{j-1})\le C\sqrt L\,|b|_2$ before
division by $h^4$. Multiply by $p$, sum over $d$ and use (8).

Nonconstant steps without markers are witnessed by sampled raw
changes. Their conditional mean activation norm is bounded by
$pK_0+pB$ where $K_0$ is the original sum of square roots of
good multiplicities. Whenever we need two adjacent witnesses
from distinct labels and at least one is a marker, the conditional
mean norm over direction pairs is at most
$$
                     C h^7(h^7+pK_0+pB).                       \tag{13}
$$
Indeed split the labels independently at random into two groups,
and count only ordered witnesses in the two respective groups.
Every eligible pair of directions retains some witnesses with
probability at least $1/4$. By Jensen the original Euclidean
norm is at most four times the average restricted norm. For
fixed groups the latter is bounded by the product of the two
activation norms, independent in the sample. This proves (13).
One may use either sheet $x,-x$ for each witness, replacing
$B,K_0$ by sums on both sheets. Thus (13) has second norm
$O(h^6)$ by (4) and the exchange array estimate.

## The square estimate

Use the [mixed norm convention](Anchored-Products.md#parameters-and-estimates)
$N_q(Y)=\|\mathbb E_H|Y|_2\|_{L^q}$ on any sublist, conditional
on the slot allocation. Let $a$ be any antisymmetric reading
of magnitude at most one on pattern steps. Set
$\mathcal D_i=(I-\operatorname{flip}_i)/2$ and
$A_{ij}=\mathcal D_i a_j-\mathcal D_j a_i$. Thus $2A$ is
the square circulation up to orientation. Split the squares
into the classes below, using the same class at all corners.
A square whose projected pattern traces a tree has zero
circulation, so it suffices to treat the other squares.
For each class $A^{(k)}$ let $C^{(k)}$ be the matrix supported
at one assigned corner per square, with
$A^{(k)}_{ij}=\mathcal D_i\mathcal D_j C^{(k)}_{ij}$ as in
[the directional representation](Free-Squares.md#a-directional-cofill-with-two-norms).
We prove
$$
 \begin{array}{c|ccc}
       &N_1(C^{(k)})&N_2(C^{(k)})&N_2(A^{(k)})\\ \hline
 \text{markers}&O(h^6)&O(h^6)&O(n)\\
 \text{other exceptions}&O(\Lambda^2\rho^2)&O(\Lambda^2\rho)&O(\Lambda^2)\\
 \text{persistent}&O(\Lambda^2\rho)&O(\Lambda^2\rho)&O(\Lambda^2\rho)
 \end{array}                                                     \tag{14}
$$
and for the last class
$$
                     N_2(Q_v C^{\rm pers})\ll h .              \tag{15}
$$
The assignments and estimates for $C$ apply also when the
circulation is replaced by any bounded charge on these squares.

### Assignments and natural norms

If a marker has a neighboring marker or active step witnessed by
a **different raw label**, assign at their common corner by (13).
Here the active step can be witnessed either by a marker or by an
unmasked sampled raw change. This gives the first row of (14).

On all remaining non-tree squares, at least three sides are
active. We can use sampled raw changes on active sides, unmasked
at both ends, with distinct witnesses for any given pair of
adjacent active sides. This follows at once without markers,
by excluding immediate reversals. To check the assertion with
markers, take a marker belonging to label $c$. The two transverse
sides, when active, can be witnessed only by $c$. The marked
side must change a slot different from the slot of $c$. Otherwise
by closure the whole walk uses only one slot. The parallel
opposite side must change the same different slot. Neither of
these two parallel changes in that slot can come from a marker,
since some transverse side is active. Both have unmasked raw
witnesses distinct from $c$. Thus neither transverse side can
itself have a marker, so any active transverse step has a raw
unmasked change of $c$. This proves the assertion. In particular
three consecutive active sides in this case can use a witness
$c$ on the middle step and witnesses different from $c$ on
the two others when the fourth side is inactive.

There is an active bad step. Without markers this is the
[usual argument](Free-Squares.md#the-squares-with-nonzero-circulation)
since the retained raw labels are fixed on the square. With
markers, if all active steps are good, their raw changes
are singletons and all errors are constant along them. They
connect all corners, so every step is good. In the notation
of the preceding paragraph, the two parallel changes distinct
from $c$ must use the same raw label by closure, and both
transverse changes must then use $c$. This is the forbidden
raw alternating square.

Assign at adjacent active bad sides if possible, otherwise at
a corner with a bad active $i$ and a good active $j$. The
conditional mean norm is bounded by $C(p B+p^2 B K_0)$ using
the original good sum $K_0$ as in
[the basic assignment](Free-Squares.md#the-squares-with-nonzero-circulation).
Together with (4) and the trivial polynomial bound on the
exponentially small exception, this gives the asserted second
norm on the assignments in the last two rows of (14).

Keep as persistent only squares assigned at a bad $i$ and
good $j$ with **both parallel $i$ steps bad and both $j$
steps good**, and where the bad incidence at the assigned
corner is not exceptional in (11). Also exclude assignments
at exceptional vertices in (7). The remaining assignments
have first norm $O(\Lambda^2\rho^2)$. Indeed use the proof of
[(3) for repeated moving changes](Persistent-Changes.md#which-sampled-squares-can-contribute).
It only needs adjacent distinct sampled raw witnesses as just
proved. Two adjacent active bad changes cost $O(p^2\mathbb E B^2)$,
and a bad step opposite the active good step costs
$O(p^2\mathbb E B T)$. If both $j$ steps are good and the other
$i$ step is good, that proof groups by the hidden change on
the opposite $j$ step, costing $O(p^2\sqrt n)$. Finally (11)
excludes at cost $O(p^2\sqrt n\,h^{1/2}\sqrt n)$ using the
grouped bound and $d_i\le2t_i$ on bad edges. These estimates
prove the first two columns of (14).

For the natural corner norms, take first a persistent square
at **any** corner. The two $i$ steps are bad. If both incident
steps are active use $O(p^2 B K_0)$. If only the bad step is
active, the good step at its other endpoint is active. Fix
$i$ and sum over its sampled witnesses and the good labels at
that neighbor. The cost is $O(p^2\sqrt n B)$ by the simultaneous
neighbor bound of [the exchange arrays](Free-Squares.md#good-and-bad-edges).
If only the good step is active, compare the two parallel good
changes at this corner and its $i$ neighbor. If their raw labels
are distinct, sum over ordered pairs by the same array bound,
at cost $O(p^2\sqrt n)$ per bad $i$. If equal, the two parallel
bad steps have identical raw change sets by closure. Thus some
sampled change distinct from the good one occurs on the raw bad
edge at the chosen corner as well, again covered by $p^2 B K_0$.
Now (4) proves the last entry of (14).

For the other exceptions use
[the unweighted natural estimate](Free-Squares.md#the-term-from-the-unweighted-circulation)
with multiplier one throughout. Its Jensen bounds use only
$p^2\mathbb E(B+T)^2=O(\Lambda^2)$ by (4). We detail the
possible differences for squares with markers. Denote the
walk by $x,y,z,w,x$ with just $xy$ active at $x$, since the
case of both incident active steps uses only distinct witnesses.
If $xy$ is bad, use the distinct witnesses on $xy,yz$
exactly as there. Suppose $xy$ good, with raw change $d$.
The middle step $yz$ has a sampled raw witness $c\ne d$
distinct also from the chosen witness on $wz$.

* For $xw$ bad, if $c$ occurs on $xw$ use $p^2 B K_0$.
  Otherwise $c$ occurs on $wz$ by closure. Thus $xy,wz$
  admit distinct raw witnesses and one may use the ordered
  pair or the Jensen estimate of that proof.
* For $xw$ good, if it changes a raw label of $F$, the
  errors at $y,w$ coincide. If either edge to $z$ is good,
  its active change preserves all errors, forcing both to be
  good, which was ruled out. Otherwise both edges to $z$ are
  bad. Jensen after squaring and counting at $z$ costs at most
  $C p^2\mathbb E B^2$ in squared norm by the distinct
  witnesses there. If $xw$ changes no raw label, $y,w$
  differ only in $d$ on $F$. The raw pattern at $z$ differs
  from both, since both $yz,wz$ have raw changes. Therefore
  the sum of their raw distances is at least three, giving
  exactly the hidden-owner exception of the natural estimate.

This proves the rest of (14). All exceptions to the exchange
array bounds for a vertex and its neighbors cost an exponentially
small probability times a polynomial bound on the actual arrays.

### Smoothing the persistent assignment

At an assigned corner let $I_i^{(d)}$ indicate that some sampled
raw change other than $d$ is present on the bad edge $i$. Define
$R_d(x)=\mathbf1_{\{S_d(x)\le2h^4\}}$. An active good step with
unmasked witness $d$ requires $R_d=1$. For each fixed output
$d$ and direction $i$, the norm over good directions $j$
of the charges witnessed this way is at most a constant times
$$
   \mathbf1_{\{d\text{ sampled}\}} I_i^{(d)} R_d g_d
           \sum_a \tau_{ia}\mathbf1_{\{(x,i)\text{ not exceptional}\}} .
$$
Use the triangle inequality in $d$, also allowing the transposed
array, and move the norm in $j$ inside $Q_v$ by Jensen.
The displayed product after removing the first indicator is
independent of the sampling of $d$. Squaring for the remaining
norm, with a loss $O(L)$ for the dyadic decomposition, bounds
$N_2(Q_v C^{\rm pers})$ by
$$
    C p\sqrt{L M}
       \left(\sum_{d,i,a}\mathbb E\mathbb E_H
                     (Q_v f_{dia})^2\right)^{1/2},              \tag{16}
$$
where $f_{dia}=I_i^{(d)}R_d g_d\tau_{ia}
\mathbf1_{\{(x,i)\text{ not exceptional}\}}$.
In detail, after removing the indicator of sampling $d$ at
cost $p$, take Cauchy–Schwarz over $d$ and the remaining sample
randomness **at each corner**. The resulting conditional bound
is $Cp\sqrt{LM}$ times the square root of the sum in (16) with
only $\mathbb E_H$ taken. Squaring and integrating proves (16)
in second norm, hence also in first norm. On each fixed cube
$$
       \mathbb E_x(Q_v f_{dia})^2
            =\mathbb E_x f_{dia} Q_{v^2} f_{dia}
            \le\mathbb E_x f_{dia} Q_{v^2}(\tau_{ia}g_d).
$$
Average $I_i^{(d)}$ at cost $p d_i\le2p t_i$. Sum first in
$i,a$ using (12) at retained $d$, then in $d$ using (7).
The sum under the root of (16) is at most $C p h^4 n$.
Thus (16) is
$$
    O\left(\Lambda^{3/2}\sqrt L\,(M/\sqrt n)^{1/2}h^2\right)
                           =O(h),
$$
since $\beta<\beta'$. This proves (15).
