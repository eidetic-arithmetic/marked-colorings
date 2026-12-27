# Fitting sparse changes into the moving owner slots

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Owner counts](Concentrated-Owners.md#counting-excess-owners) · [Comparison with a global correction](Correcting-Owners.md#a-criterion-in-terms-of-uncancelled-changes)

## The local estimate

Take any finite binary palette on the $n$-sets of $2n$ points
with Hamming distance at most $2s+1$ on each exchange, for
an integer $s\ge0$. At point $a$ designate $s_a\le s$ labels,
all disjoint, comparing each to a signed point indicator.
Write $e$ for their error bits and $F$ for the list of all
other labels. Suppose
$$
       \sum_a(s-s_a)+\mathbb E|e|=O(\sqrt n).                   \tag{1}
$$
Here $|e|$ is the number of errors. There is no complement
condition. On the original problem of $N\ge2ns$ labels
opposite at complements, (1) holds by
[trimming the owner lists](Concentrated-Owners.md#counting-excess-owners).
It also holds on every [adaptive slice](Adaptive-Slices.md#result).

Choose a uniform matching and a uniform transversal $x$,
writing $x^i$ for the flip of pair $i$. Along this edge
the designated labels at the moving points change exactly
$2s-b_i(x)$ times, where
$$
       b_i(x)=\sum_{a\in i}(s-s_a)+
          \#\{\text{errors owned in pair }i
                                 \text{ changing on this flip}\}.
$$
All remaining changes on the edge are recorded in a set
$D_i(x)$, consisting of changes of $F$ and of errors owned
**outside** pair $i$. In particular
$$
       |D_i|\le 1+b_i,\qquad \mathbb E\sum_i b_i=O(\sqrt n).    \tag{2}
$$
The latter counts errors at both ends. These are ordinary
sets of label indices.

On each edge choose any subset $L_i(x)\subset D_i(x)$ by
a rule symmetric between $x$ and $x^i$, allowed to see the
whole matching and palette. Suppose each label occurs in
at most $T$ of these sets at any corner, $1\le T\le n$.
Then
$$
       \boxed{\mathbb E\sum_i (|L_i(x)|-b_i(x))_+
                    \ll n^{1/3} T^{2/3}.}                      \tag{3}
$$
Thus one can assign these changes injectively on each edge
to its $b_i$ available slots with this bound on the expected
number left over. All assignments may be taken unchanged
under complementation if the original labels are opposite
at complements and the choices of $L_i$ have that symmetry.

For example take any subcollection of the edges, symmetric
between endpoints, and count the multiplicity of each label
in $D_i$ just on those edges. Keep the changes on them
with multiplicity at most $T$ at **both** ends. In particular
one may use just the edges with $b_i>0$. For this choice,
at $T=n^{1/7}$ one has both of the following estimates.

* The expected number of retained changes left over in
  (3) is $O(n^{3/7})$.
* For each unretained change charge an endpoint where its
  label has multiplicity greater than $T$. If $k'_c$ counts
  incidences charged to the corner for label $c$, then
  $\mathbb E\sum_c\sqrt{k'_c}=O(n^{3/7})$.

Indeed write $k_c$ for the multiplicity of $c$ on these
edges at the current corner. The charged sum is at most
$\sum_{c:k_c>T}\sqrt{k_c}\le\sum_c k_c/\sqrt T$.
The expectation of $\sum_c k_c$ is $O(\sqrt n)$ by (2)
since only edges with $b_i>0$ were retained for this example.

This gives a power saving in a local assignment problem in
which the full count of bad changes can have order
$\sqrt{n/\log n}$, as in [the switching example](Switching-Owners.md#sharpness-of-three-estimates).
The estimate allows different assignments on parallel edges.
It does not by itself give a single
[contraction correcting the owners](Correcting-Owners.md#a-criterion-in-terms-of-uncancelled-changes).

## A path bound with fixed pairs

For any fixed matching of $r$ pairs in the middle layer of
$2r$ points and any binary coloring of that layer, take a
uniform transversal $X$. The expected minimum number of
changes on a shortest Johnson path from $X$ to its complement
is $O(\sqrt r)$. Every intermediate set can have exactly
one full pair and one empty pair. Thus the same estimate
holds with other points fixed on a larger Johnson layer.
No permutation symmetry of the coloring is needed.

Here are the details, adapting the
[sphere construction](Sphere-Coupling.md#the-sphere-inequality).
The case $r\le1$ is immediate. At each intermediate radius
$1\le k\le r-1$ use the uniform law at distance $k$ from
$X$ among sets with one full and one empty pair. This law
is specified by an ordered choice of the full and empty
pairs and a choice of $k-1$ of the other $r-2$ pairs on
which to take the opposite choice from $X$.

To couple radii $j-1,j$ for $2\le j\le r-1$, take a uniform
row $S$ of size $r-1$ with one empty pair and all other pairs
partial. More precisely, given $X$, choose the empty pair
uniformly and take the point opposite $X$ on a uniform
$j-1$ of the partial pairs, agreeing with $X$ on the others.
For the nearer set extend $S$ within one of the $j-1$
opposite partial pairs. For the farther set extend it within
one of the $r-j$ agreeing pairs. Uniform choices on each side
give just the required laws, by the description above.
Couple these choices to minimize disagreement. Since all
extension pairs across the two groups are adjacent, this
costs the absolute difference of their color proportions.

Now average $X$. Given $S$, the nearer group is a uniform
$(j-1)$-subset of the $r-1$ partial pairs, since $X$ is a
uniform transversal. The conditional mean cost is at most
$$
       \frac{r-1}{2\sqrt{(r-2)(j-1)(r-j)}}
$$
by the hypergeometric variance. Sum over $j$ and allow cost
one each at the first and last step. Concatenation by the
common intermediate laws yields the claimed $O(\sqrt r)$.
In particular, using the parity of the palette as the color,
the mean Hamming distance from one transversal to the other
is at most $2sr+O(\sqrt r)$ since an edge of distance $2s+1$
must change parity.

## Which changes persist under noise?

Independently open each matching pair with probability
$\theta\in(0,1]$, obtaining a set $R$ of indices. Keeping the
other choices of $x$ fixed, rerandomize the choices on $R$
independently to obtain $y$. We have
$$
                  \mathbb E D_{F,e}(x,y)\ll\sqrt{\theta n},     \tag{4}
$$
where $D_{F,e}$ denotes joint Hamming distance on $F,e$.
Indeed given the set of pairs that actually switch, $x$ is
still uniform. Apply the fixed-pair path bound on them. If
$k$ pairs switch, the palette distance is exactly
$$
  2sk-\sum_{a\ {\rm moving}}(s-s_a)+D_{F,e}(x,y)
                           -2D_e^{\rm mov}(x,y),
$$
where the last distance counts error changes at moving points.
Each endpoint is uniform given the moving pairs, so on
averaging the deficit and the last term cost $O(\theta\sqrt n)$
by (1). Jensen gives (4).

Let $M_i(x)$ count members of $L_i(x)$ which do **not**
change between $y$ and $y^i$. We suppress the dependence
on $y$ in the notation. Then
$$
        \mathbb E\sum_i M_i(x)\ll T\sqrt{\theta n},\qquad
        \mathbb E\sum_i |b_i(y)-b_i(x)|\ll\sqrt{\theta n}.       \tag{5}
$$
Indeed a discrepancy in a change of a fixed label requires
the label to differ between $x,y$ or between $x^i,y^i$.
The first comparison costs at most $T$ times (4) by the
multiplicity bound. The second has the same estimate by
flipping the two inputs simultaneously in each summand
and using $L_i(x)=L_i(x^i)$. For the second assertion
use the same argument with the errors owned in pair $i$
in place of $L_i$, now disjoint for different $i$.

In each term of (5), restricting the sum to $i\in R$
multiplies its expectation by **exactly** $\theta$. Indeed
the indicator of opening $i$ is independent of $x$ and
all randomness on other pairs, and whether $i$ opens can
only affect the choice of $y$ on that pair. Both comparisons
use just the unordered edge $y,y^i$. In particular the
local changes have a stability estimate even on the
directions selected for rerandomization.

## Paying for the surplus

Let $J=J(x)$ consist of indices with $|L_i|>b_i$, put
$Z=\mathbb E|J|$ and take $I=J\cap R$. By (2) each surplus
is exactly one, so the left side of (3) is $Z$.
At $x$, put a mark on every occurrence in an $L_i$ for
$i\in I$, then erase the mark if that label occurs in
another $L_j$ with $j\in I$, or if it is an error whose
owner pair belongs to $I$. The expected number erased is
at most
$$
                 \theta^2(T+1)(Z+O(\sqrt n)).                \tag{6}
$$
Indeed there are $|J|+\sum_{i\in J} b_i$ original candidate
occurrences before opening. The own index and any competing
index must both open, and any error in $L_i$ is owned
outside $i$. This proves (6) by (2).

Condition on the matching, $x,R$ and all choices of $y$
off $I$. The choices of $y$ in $I$ are independent fair
bits. Let $y^I$ flip all those choices. We have
$$
          \mathbb E[D_{\rm palette}(y,y^I)\mid
                  \text{conditioning}]\le 2s|I|+O(\sqrt{|I|})  \tag{7}
$$
by the fixed-pair bound. We lower bound this distance by
following the direct path flipping each $i\in I$ once in
a fixed order. Let $y_i$ be the point just before flipping
$i$. Each $y_i$ has the same conditional law as $y$.

First, the designated labels owned in $I$ contribute at least
$$
  2s|I|-\sum_{i\in I} b_i(y_i)
       -\sum_{i\in I}
        \#\{\text{errors owned in }I\setminus\{i\}
                            \text{ changed on }y_i,y_i^i\}.   \tag{8}
$$
Next consider each surviving mark on index $i$. It is a
label outside those counted in (8). It contributes one if
it changes on step $i$ and no other step changes it.
The total of the last sum in (8) and these unwanted changes
on other steps is bounded by the number of changes in the
sets $D_i(y_i)$ lying outside the surviving marks of
their own steps. Indeed surviving marks are pairwise distinct
and are outside the designated labels owned in $I$.

Write $m_i$ for the number of marks surviving on $i$ and
$h_i$ for the number among them absent from $D_i(y_i)$.
The unwanted changes just counted are therefore at most
$$
         \sum_{i\in I}(1+b_i(y_i)-m_i+h_i)
       \le\sum_{i\in I}(|b_i(y_i)-b_i(x)|+|L_i(x)|-m_i+h_i)
$$
by (2) and $i\in J$. Since $h_i$ is bounded by the number
of missing changes in (5) at $y_i$, taking expectations
in (8) and in the mark count gives
$$
 \mathbb E D_{\rm palette}(y,y^I)
  \ge 2s\mathbb E|I|+\theta Z
       -O\big(\theta T\sqrt{\theta n}+
                   \theta^2(T+1)(Z+\sqrt n)\big).
$$
Here one may use (5) at $y_i$ since the conditional law
equals that of $y$, and then enlarge the sums of nonnegative
errors from $I$ to $R$.

Combine with (7), using
$\mathbb E\sqrt{|I|}\le\sqrt{\theta Z}$, and divide by $\theta$:
$$
        Z\le C_5\left(\sqrt{Z/\theta}
                    +T\sqrt{\theta n}+\theta T(Z+\sqrt n)\right).
$$
Choose $\theta=c(nT^2)^{-1/3}$ with a small enough fixed
$c>0$, so $\theta T\le c$. Absorb the term in $Z$ and use
$\sqrt{Z/\theta}\le \eta Z+1/(4\eta\theta)$ for sufficiently
small fixed $\eta>0$. This yields (3).
