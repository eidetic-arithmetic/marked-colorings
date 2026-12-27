# Comparing two polar ranks at a monochromatic path

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A bound from one family of orders

Let $f,g$ be binary quadratics on $n$ choice bits, with polar
matrices $V,W$. Thus
$$
       f(z)=c_f+b_f^\top z+\sum_{i<j}V_{ij}z_i z_j,
$$
where $V$ is symmetric with zero diagonal, and likewise for $g$.
Write $G_f$ for the starts of monochromatic paths for $f$ that
flip every bit once. Assume
$$
                 G_f\ne\varnothing,
       \qquad f+g\text{ is constant on }G_f.                 \tag{1}
$$
Then
$$
                         \operatorname{rank} W
                        \le \operatorname{rank} V.           \tag{2}
$$

For an order $\pi$, let $L_V(\pi)_i$ count earlier neighbors
of $i$ modulo two, and let $A$ have columns
$$
                     \sum_{j\text{ before }i}V_{ij}(e_i+e_j).
$$
Use the [isotropic order lemma](Common-Orders.md#increasing-rank-on-an-isotropic-subspace)
on $\ker V$ to choose $\pi$ such that
$$
                 P=\ker A^\top,\qquad
                 P\cap\ker V=K_V\cap\ker V,
$$
where $K_V$ is the space of vectors constant on each graph
component. In particular $K_V\subseteq P$, including on
components with odd degrees. Put
$$
                B=VP,\qquad L=B^\perp,\qquad U=P+\ker V.
$$
Since $A+A^\top=V$, $P$ is totally isotropic for $V$.
Thus $U\subseteq L$, $VU=B$ and
$\dim U=\dim B+\dim\ker V$.

Inserting the successive vertices of $\pi$ at the beginning
or end gives the change vectors
$$
                  b_f+Vx+L_V(\pi)+Ay
$$
from $x$, with $y$ arbitrary. Zero is attained. Indeed the left
kernel of $(V\ A)$ is $K_V\cap\ker V$, spanned by indicators
of components with all degrees even. On these the sum of
$b_f+L_V(\pi)$ vanishes since the sum of $L_V$ is independent
of the order on each component and $G_f$ is nonempty. Once
$x_0$ is any solution, the possible starting points are exactly
$x_0+L$, since $V(x+x_0)$ must annihilate $P$.

By (1), $f+g$ is constant on $x_0+L$. Taking second differences
in $L$ gives $(V+W)L\subseteq B$. In particular
$$
                          WU\subseteq B.
$$
Comparison of dimensions gives (2). If the ranks are equal,
all the bounds are equalities, so
$$
                       WU=B,\qquad W^{-1}B=U.                \tag{3}
$$
In particular $U$ is then totally isotropic for $W$ too.

## Equality gives a simultaneous start

Interpret $g$ as the transversal colors of a matching of $n$
pairs. Assume its extension to the middle layer is quadratic in
the singleton choices for **each** fixed pattern of pair counts.
The polynomials for different patterns may be unrelated.

**In case of equality in (2), some $x\in G_f$ admits a
monochromatic geodesic for $g$ from $x$ to $\bar x$.**
This second path may leave the transversal cube. The first path
stays on it.

Use the isotropic order lemma for $W$ on $U$ to get an order
$\tau$ with insertion matrix $A'$ satisfying
$$
                \ker (A')^\top\cap U=K_W\cap U=:H .
$$
As we vary $x\in x_0+L$ and the insertions for $\tau$, the
possible change vectors for $g$ form the coset
$$
         b_g+Wx_0+L_W(\tau)+WL+\operatorname{im} A'.
$$
The annihilator of its direction space is precisely $H$ by
(3), since $L^\perp=B$.

Choose a set $I$ of coordinates restricting to a basis of $H^*$.
Some change vector $c$ in this coset is supported on $I$, since
the values of $c$ on $I$ can realize any functional on $H$.
No two elements of $I$ lie in the same component of $W$,
since $H\subseteq K_W$. Moreover the number $r$ of changes
is even. Indeed $G_f$ is closed under complementation by path
reversal, so (1) gives $g(x)=g(\bar x)$ for all $x\in G_f$.

Choose a realizing start and order. In $g$ we may perform
separate component paths independently, by additivity. In each
component with a change, pause just before that change. In each
other component pause at the initial point. With all but the $r$
changing bits fixed at this pause, the colors are checkerboard,
as the changing bits lie in different components.

For any $h\in H$, reverse the paths on the components indicated
by $h$. The new start still belongs to $x_0+L$ since
$H\subseteq U\subseteq L$. In a reversed component with a
change, the new pause just before that change is at the old
vertex immediately after it, changing only the marked bit
at the pause. In a reversed component without changes, pause at
the new end to keep the old pause fixed. Thus all $r$ marked
bits can be oriented independently at the pause, with all other
choices unchanged, since $H$ projects onto the full cube on $I$.

By the [checkerboard step](Matching-Sections.md#the-checkerboard-step)
there is a monochromatic geodesic on the $r$ pairs between
complementary transversals, since $r$ is even. Choose the
reversals to meet its initial point. After this crossing, finish
the component paths past their changes, using the unperformed
zero-change segments. This is the required $g$ path. For the
same start an $f$ path exists by the construction of $x_0+L$.

## Six outside points force a strict rank maximum

Let $h$ be an antipodal binary coloring on the $m$-sets of
$2m$ points. Fix six points $D$ and pair everything else.
For each triple $R\subset D$ call the coloring with $R$ fixed
the row $R$. Write $f_R(x)=h(R\cup x)$ on transversals.

Suppose there is **no** one-change geodesic to a complement.
If $f_R$ is quadratic and $G_{f_R}\ne\varnothing$, then for
every $S\notin\{R,D-R\}$ whose row is quadratic on each
pattern of pair counts,
$$
                    \operatorname{rank} V_S
                     <\operatorname{rank} V_R,               \tag{4}
$$
where $V_F$ denotes the polar matrix of $f_F$.

Indeed for any $x\in G_{f_R}$ take the monochromatic geodesic
from $R\cup\bar x$ to $R\cup x$. Follow it by any geodesic
in $D$ from $R$ to $D-R$. The three new exchanges must all
change color, since the ends are opposite and one change is
excluded. Hence
$$
                 f_T(x)=f_R(x)+d(T,R)\pmod2
                         \qquad(T\in\tbinom D3).              \tag{5}
$$
This proves (1) for $f_R,f_S$. Equality in (2) would give a
common start of monochromatic geodesics in rows $R,S$, allowing
mixed pairs. The same argument would give (5) from both roots,
which is impossible. In fact $d(T,R)+d(T,S)$ modulo two is
$|T\cap(R\triangle S)|$ modulo two, nonconstant since
$R\triangle S$ is nonempty and proper.

In particular if every row is quadratic on every pattern of
pair counts, **at most one complementary pair of rows** can have
monochromatic transversal paths. This applies to a cubic in point
indicators whenever every third difference on three of the
matched directions vanishes, by the
[coefficient test](Matching-Sections.md#a-cubic-test-and-parallel-classes).
For any such matching it suffices to find two noncomplementary
rows where every component with all degrees even has complement
difference zero, by the
[quadratic order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize).
