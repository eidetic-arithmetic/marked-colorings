# Antipodal walks on odd-degree forests

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two walks for every antipodal coloring

Color the $m$-subsets of $[2m]$ in two colors, with opposite colors
on complementary sets. An exchange removes one element and inserts
another. Its **coordinate edge** joins these two elements in $[2m]$.

For $m\ge2$ both of the following walks exist. Each starts at some
$m$-set and ends at its complement.

1. There is a walk changing color at every exchange whose coordinate
   edges form a spanning tree, each used once.
2. There is a walk changing color just once whose coordinate edges
   form a spanning forest with **at least two components**, each edge
   used once. In particular it has at most $2m-2$ exchanges.

Every coordinate has odd degree in either conclusion, since its
membership changes an odd number of times. For the second walk one
can put the change last by rotating, appending the removed prefix
with sets complemented. This gives a monochromatic walk of at most
$2m-3$ exchanges between two sets sharing exactly one element.

The [geodesic question](Cut-Paths.md#relation-to-instability-in-consensus)
asks for the second walk with the forest a perfect matching. A forest
with $h$ components has $2m-h$ edges. Thus the excess over the desired
length is $m-h$, or equivalently the sum of $(\deg i-1)/2$ over all
coordinates.

## A flat-form calculation

Put $n=2m$ and use the unit sphere $S^{n-1}$ with position vector $z$.
Write $V=\bigwedge^m\mathbb R^n$ in the coordinate basis indexed by
$m$-sets, $J$ for Hodge star on $V$, and
$$
                    \tau(M)=\operatorname{tr}(JM).
$$
Thus $J$ exchanges complementary basis vectors up to signs. On
matrix-valued forms commuting with $J$, $\tau$ has the ordinary
graded cyclic rule. Products use matrix multiplication and exterior
multiplication of forms.

Let $g(z)=I-2zz^{\mathsf T}$ and $G=\bigwedge^m g$. The one-form
$$
 U=G^{-1}dG
   =2\sum_{i<j}(z_i\,dz_j-z_j\,dz_i)R_{ij}
$$
is flat, meaning $dU+U^2=0$. Here $R_{ij}$ is the infinitesimal
action of $E_{ij}-E_{ji}$, acting on one wedge factor at a time.
It exchanges $i,j$ up to sign if exactly one occurs and gives zero
otherwise. The formula follows by multiplying $g^{-1}dg$ and using
$z^{\mathsf T}dz=0$. Rotations preserve Hodge star, so the $R_{ij}$
commute with $J$.

We first record
$$
                         \int_{S^{n-1}}\tau(U^{n-1})\ne0.       \tag{1}
$$
The integrand is rotation invariant by the formula for $U$ and
invariance of $J$. At $z=e_1$ its coefficient in the tangent
coordinates is
$$
        2^{n-1}(n-1)!\,\tau(R_{12}R_{13}\cdots R_{1n}).
$$
Indeed a permutation fixing $1$ changes the trace here by its sign,
since a coordinate permutation conjugates $J$ to its determinant
times $J$. This cancels the sign from reordering the differentials.
Exactly two starting sets survive the product. In order of application,
the exchanges all use $1$, and each other coordinate just once.
Its initial membership must be opposite to the current membership
of $1$. This alternates, giving $m$ initial elements for either
choice at $1$. Both starting sets go to their complements up to sign.
The diagonal terms after applying $J$ are equal since the two starts
are interchanged up to sign by $J$ and the whole operator commutes
with $J$. This proves (1).

Let $D$ be diagonal with entries $+1,-1$ according to the coloring.
Then $DJ=-JD$. Split
$$
               a=\tfrac12(U+DUD),\qquad b=\tfrac12(U-DUD).
$$
The exchanges in $a$ preserve color and those in $b$ change it.
Both forms commute with $J$, and $U'=DUD=a-b$ is flat as well.
We claim
$$
          \int\tau((2b)^{n-1})
           =\int\tau(U^{n-1})-\int\tau((U')^{n-1})
           =2\int\tau(U^{n-1}).                               \tag{2}
$$
All unmarked integrals here are over the sphere. The last equality
uses $DJ=-JD$.

For the first equality, integrate over the three oriented sides of
the triangle of one-forms with vertices $0,U',U$. Along a side $C(t)$
integrate
$$
           \int_0^1\!\!\int \tau\big(\dot C(t)
                         (dC(t)+C(t)^2)^{m-1}\big)\,dt.
$$
The sum is zero. Indeed over the product of the triangle and sphere
take its affine family $C$ with no parameter components and form
$\mathcal R=d_{\rm total}C+C^2$. The form $\tau(\mathcal R^m)$ is
closed by $d_{\rm total}\mathcal R=\mathcal R C-C\mathcal R$.
On each side its integral is $m$ times the displayed expression,
by graded cyclicity. Apply Stokes. For a straight segment joining
flat forms $C_0,C_1$, its sphere curvature is
$t(t-1)(C_1-C_0)^2$. Thus all three side integrals reduce to the
same nonzero scalar times $\int\tau((C_1-C_0)^{n-1})$, giving (2).

## Extracting the walks

By (1) and (2), $\int\tau(b^{n-1})\ne0$. A contributing matrix
product is a walk to the complementary set by the trace against $J$,
and all exchanges change color. Its $n-1$ one-forms are proportional
to $z_i\,dz_j-z_j\,dz_i$ on the coordinate edges. These edges cannot
have a cycle, including a repeated edge. On the dense open set where
all $z_i$ are nonzero, divide the form on each edge by $z_i z_j$.
The results are differences $dz_j/z_j-dz_i/z_i$, linearly dependent
around a cycle. This proves the first conclusion.

For the second, flatness of $a\pm b$ gives
$$
                R=da+a^2=-b^2,\qquad db+ab+ba=0.
$$
Consequently $dR=Ra-aR$ and $\int\tau(bR^{m-1})\ne0$. To force a
term $da$ in place of two exchanges, use the graded derivation
$\nabla T=dT+aT-(-1)^{\deg T}Ta$. It kills $b$ and $R$, satisfies
$\nabla a=2R-da$, and $\tau\nabla=d\tau$. Hence
$$
 0=\int d\tau(baR^{m-2})
   =-\int\tau\big(b(2R-da)R^{m-2}\big),
 \qquad
             \int\tau\big(b\,da\,(da+a^2)^{m-2}\big)\ne0.
$$

Choose a contributing product in the expansion. Each $da$ acts by
a **single** color-preserving exchange with a two-form proportional
to $dz_i\,dz_j$. Each $a$ or $b$ acts by a single exchange with
the one-form used above. There is just one change of color, from
$b$. If there are $p\ge1$ factors $da$, there are $n-1-p$ exchanges.
The coordinate graph is acyclic. A cycle of one-form edges was
excluded above, and a cycle containing even one two-form edge would
use more differential factors than coordinates on that cycle.
Thus the forest has $p+1\ge2$ components, as claimed.

## Which repetitions cost anything

Suppose on $2m$ points at rank $k=m-1$ there is a saving
to $W+2d+1$ names at demand $e(S)+d$, where $e_i\ge0$
are integer weights of sum $W$ and $1\le d\le k$. Use
[complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path).
Color a middle set $X$ high when $|P(X)|\le e(X)+d$ and
low otherwise. This choice of names for the two sides agrees
with the cut there, since $u_i=e_i+1$ and $r=k-d$.

For every one-change walk to a complement let $d_i$ be the
number of exchanges using point $i$, with repetitions counted.
Then
$$
                     \sum_i e_i(d_i-1)/2\ \ge\ d.               \tag{3}
$$
Indeed if $X,Y$ exchange $i,j$, the palettes share at least
$e(X\cap Y)+d$ names. At two high sets the Hamming distance
is therefore at most $e_i+e_j$. At two low sets apply the
same calculation at the complements. In general use both the
intersection bound and the one for the opposite intersection.
The distance is at most $e_i+e_j+1$. Summing along the walk
gives $W+2d+1\le1+\sum_i d_i e_i$, as claimed.

Thus the forest in the second conclusion has at most $m-2$
extra pairs of uses, and a saving requires those pairs to
carry total weight at least $d$. In particular, the full
price follows for a cut admitting such a forest with every
marked point a leaf. Repeated unmarked points are free.
