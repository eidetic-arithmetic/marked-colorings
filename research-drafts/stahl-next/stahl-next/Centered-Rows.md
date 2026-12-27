# Centered row constraints on a hypothetical failure

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Four labels with exact complement symmetry

Color the $m$-sets of $2m$ points antipodally by $h\in\{0,1\}$.
Suppose no shortest path to a complement changes color only once.
Write $g^*$ for the [modified cost](Thirteen-Signs.md#the-modified-cost).
There is a symmetric function $f(X,Y)\in\{0,1,2,3\}$ with
$$
 \begin{aligned}
 f(X,Y)&\equiv h(X)+h(Y)\pmod 2,\\
 f(X,Y^c)&=3-f(X,Y),\\
 f(X,Y)&=g^*(X,Y) &&\text{if }\operatorname{dist}(X,Y)<m/2,\\
 f(X,Z)&\le f(X,Y)+|h(Y)-h(Z)|
      &&\text{if }YZ\text{ is a step away from }X.
 \end{aligned}                                                     \tag{1}
$$
Indeed $g^*(X,Y)+g^*(X,Y^c)\ge3$ by concatenation and the
hypothesis. At distance exactly $m/2$ use $f=g^*$ whenever
$g^*\le1$, and $f=3-g^*(X,Y^c)$ whenever that other cost is
at most one. These cases are disjoint. If neither holds, take
two for equal colors and one for different colors. At larger
distances use the complement rule. Symmetry follows from
symmetry and simultaneous complement invariance of $g^*$.
We have $f\le g^*$ everywhere. For a step starting below the
middle distance this gives the last inequality directly. All
other steps reduce to those by reversing and complementing the
moving endpoint.

## Coupling the rows through a common edge

Write $n=m+1$. Fix a center $X$ and an $(m-1)$-set $S$. Take all
$n$ extensions of $S$, labeled by $f(X,\cdot)$. If $r=|X\setminus S|$,
exactly $r$ extensions are at distance $r-1$, with the others at
distance $r$. Thus the highest farther label is at most one plus
the lowest nearer label by (1) and parity. These rows can be
recorded just by the counts of the four labels on each side.

Here is a compatibility test on the row distributions at
**successive** values of $r$. At fixed $r$, sample $X,S$
uniformly subject to $|X\setminus S|=r$. Sample distinct extensions
$Y,Z$ uniformly in one of the following three ways, whenever
there are enough choices.

* Take one nearer and one farther, in that order.
* Take both farther.
* Take both nearer.

In every case $YZ$ is a uniform ordered Johnson edge. Use two
rows for this edge. The first is the one just sampled. For the
second use $X^c$ as center, $(Y\cup Z)^c$ as lower set, and
$Y^c,Z^c$ as selected extensions. Both labels are unchanged.
The second row in the three cases is respectively a uniform
row with one nearer and one farther at parameter $r$, a uniform
row with both nearer at parameter $r+1$, or a uniform row with
both farther at parameter $r-1$. These assertions follow by
complementation and counting the positions of the two exchanged
points in $X$.

For each row let $a$ count extensions differing in color from its
first selected extension. Write $a,b$ for the two row counts,
and $e=|h(Y)-h(Z)|$. The joint law of $(a,b,e)$ depends only
on the uniform ordered edge. Now exclude both selected extensions
in each row. Let $u,v$ count the remaining nearer extensions
in the two rows. In the three cases they are
$(r-1,r-1),(r,r-1),(r-2,r-1)$ respectively. Among these nearer
extensions, the counts of colors different from the first are
conditionally independent given $(a,b,e)$, with respective laws
$$
                \operatorname{Hyp}(n-2,a-e,u),\qquad
                \operatorname{Hyp}(n-2,b-e,v).                     \tag{2}
$$
Here $\operatorname{Hyp}(N,K,s)$ counts successes from $s$
uniform draws without replacement among $N$ points with $K$
successes. For the proof condition first on $Y,Z$. The $u$
nearer extensions are specified by a uniform subset of the
outside of $Y\cup Z$ lying in $X$. The $v$ on the other side
are specified independently by a uniform subset of $Y\cap Z$
omitted from $X$. Their laws use only the indicated counts,
giving the conditional independence.

In particular one may refine the product distribution in (2)
by the two selected labels. Its two marginals, each retaining
**both** labels, have to be the laws obtained by sampling in the
respective four-label rows. This includes links between rows
where a vertex is on opposite sides of the two splits.

## A variance bound tying the sides together

Take a uniform ordered pair $X,Y$ at distance $k$, $0<k<m$.
For $i\in Y$ let $a_i$ count the points outside $Y$ which, when
exchanged with $i$, change its color. Let $d_i$ count just those
such points in $X\setminus Y$. Take any real vector-valued
function $w$ of $(a_i,d_i)$, writing its value as $w_i$.
Let $A$ average the $w_i$ over $Y\setminus X$, and $B$ over
$Y\cap X$. Define
$$
                 M=\frac{k A+(m-k)B}{m},\qquad D=A-B.
$$
For **any** random label $L$ on the pair, write $M_L,D_L$
for the conditional means given $L$. Then, in the positive
semidefinite order,
$$
      \mathbb E\left[M_L M_L^\top+
           \frac{k(m-k)(m-1)}{m^2}D_L D_L^\top\right]
       \preceq \mathbb E_{X,Y,i} w_i w_i^\top,                    \tag{3}
$$
with $i$ uniform in $Y$. Before taking the conditional means
the two sides are **equal**. Indeed given $Y$ and $X\setminus Y$
all $w_i$ are fixed, and $Y\setminus X$ is an independent
uniform $k$-sample. Its sample mean has covariance
$(m-k)/(k(m-1))$ times the population covariance with denominator
$m$. Since $D=m(A-M)/(m-k)$, the equality follows. Conditional
averaging can only decrease each second moment.

For $L=f(X,Y)$ both means on the left are read directly from
the row distributions. For $A$ use the row $Y-i$ with $Y$ a
uniform farther extension at parameter $k$. For $B$ use it with
$Y$ a uniform nearer extension at parameter $k+1$. In either case
$a_i$ is the number of labels of opposite parity to $L$, and $d_i$
counts those among nearer extensions. On the right $d_i$ given
$a_i$ has law $\operatorname{Hyp}(m,a_i,k)$. Thus even the
indicator vector of **all** profiles $(a_i,d_i)$ can be used
in (3).

For example in dimension fourteen a failure requires these
simultaneous restrictions at $k=6,7$ with mean label $3/2$ at
distance seven, and mean below $153/125$ at distance five by
[the five-step estimate](Thirteen-Signs.md#five-steps-at-either-end).
Whether these constraints together exclude a failure is open.
