# A two-dimensional waist for the corrected palette

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Winding on the cube](Cube-Winding.md#winding-on-the-squares) · [Square fitting](Square-Fitting.md)

## The estimate

Let $f$ be a list of signs on a middle Johnson layer, of
exchange distance at most $2s+1$ for $s\ge0$ integral.
Use a fixed matching cube of $n\ge2$ pairs. Designate $2s$
labels per pair, all lists disjoint. Write $g$ for signed
point comparisons for them and zero for all other labels.
Take
$$
          Y(x)=\tfrac12(f(x)-g(x)),\qquad
          a_i(x)=e_i(x)+e_i(x^i),\qquad
          J=\mathbb E_x\sum_i a_i(x)^2,
$$
where $e_i$ counts errors against the designations on
pair $i$, and $x$ is uniform. Assume $f$ is opposite on
opposite cube corners, so $Y$ is odd.

For **every odd map** $Z$ from the values of $Y$ to the
complex plane, Lipschitz with constant at most one from the
sum norm to Euclidean distance, and every $2\le r\le\sqrt n$,
$$
         r^2\ll n\,\Pr\{|Z(Y(x))|<r\}+\sqrt{nJ}+J .             \tag{1}
$$
The map can be nonlinear and selected after fixing the
matching. The same estimate holds averaged over any law
of matching cubes and designations, with $J$ averaged too.

If $Q=\mathbb E\sum_i e_i$, then $J\le8sQ$. Thus, for
example, when $s$ is bounded and $Q=O(\sqrt n)$ every such
two-dimensional test satisfies
$$
             \Pr\{|Z(Y(x))|<r\}\gtrsim r^2/n
                 \quad(C n^{3/8}\le r\le\sqrt n)
$$
for a sufficiently large constant $C$. In particular, for
$N=2ns+\Delta$ signs one has $\|Y(x)\|_1\ge\Delta/2$
everywhere. If some test retains a fixed positive fraction
of this lower bound, (1) gives $\Delta=O(n^{3/8})$ in
this regime. The existence of such a test is an additional
condition.

## Clean squares and a planar form

The edge bound implies
$$
                  \|Y(x)-Y(x^i)\|_1\le 1+2a_i(x).
$$
Indeed the nonmoving changes number at most one plus
the missing changes among the moving designations. Each
missing change requires an endpoint error. On a moving
designation the sum distance of the corrected coordinate
costs at most the sum of its two error indicators.

Call an edge clean if $a_i=0$. Around any square of four
clean edges the walk of $Y$ consists of stays and immediate
reversals, allowing cyclic reordering. In fact the two
moving pairs have all their designations correct at all
four corners, so each step of $Y$ is a stay or a change
of one other label. The only closed walk not of the stated
form alternates two different labels. Then both diagonals
of $f$ have distance $4s+2$, impossible by the
[extra Johnson neighbor](Complete-Fold.md#the-last-square).

Write $z(x)=Z(Y(x))$. On the plane use the one-form
$$
               \omega(z)=\frac{\operatorname{Im}(\bar z\,dz)}
                                     {\max(r^2/4,|z|^2)}.
$$
For each oriented cube edge take $w$ equal to the integral
along the straight segment of its endpoints under $z$.
It reverses sign with the edge and is unchanged at the
opposite edge by oddness. The coefficients of $\omega$
are bounded by $2/r$ and Lipschitz with constant $O(r^{-2})$.
In particular on a square, with $L_i,L_j$ the larger sum
lengths under $Y$ in each of its two directions, the
absolute circulation is at most $C L_i L_j/r^2$. This
follows by bilinear interpolation of the four plane
vertices on a unit square, as its two partial derivatives
have norms at most $L_i,L_j$. Apply Stokes, smoothing
the coefficients first and then taking limits. On a clean
square the circulation is zero by immediate reversal.

For $D_i=(I-\operatorname{flip}_i)/2$, the matrix
$A_{ij}=D_iw_j-D_jw_i$ is half this circulation, up to sign.
For every square that is not clean, select an edge of
largest $a$ in each direction. Charge to their common corner
and let $H_{ij}$ be $A_{ij}$ only at this corner, using the
same corner in both orders of the axes. Put all other
entries zero. Writing $J(x)=\sum_i a_i(x)^2$,
$$
                 |H(x)|_2\ll
                  r^{-2}\left(\sqrt{nJ(x)}+J(x)\right).        \tag{2}
$$
Indeed $L_i\le1+2a_i(x)$ and similarly for $j$ **at the
charged corner**. At least one of the two counts is
positive. Bound the product by
$C(a_i(x)+a_j(x)+a_i(x)a_j(x))$ and take the Euclidean norm
in $i,j$.

## Testing at small values as well

Put $\zeta(x)=z(x)/\max(r/2,|z(x)|)$, and abbreviate by
$E$ the event $|z(x)|<r$. For $w_i=w(x,x^i)$ set
$$
                   b_i(x)=|\zeta(x^i)-e^{\mathrm i w_i}\zeta(x)|.
$$
If the whole segment is outside the open disk of radius
$r/2$, then $b_i=0$, by the angular integral. This applies
to every clean edge with neither end in $E$, since the length
is at most $1\le r/2$. On any segment of length $l$ we have
$b_i\ll l/r$ since $\zeta$ as a function of $z$ is
$O(1/r)$-Lipschitz and $|w_i|\le 2l/r$. Thus
$$
        \mathbb E\sum_i b_i^2
                \ll \left(n\Pr(E)+J\right)/r^2.                \tag{3}
$$
Indeed on edges with $a_i>0$ use $l\le3a_i$, and on
the others $l\le1$. Both ends have the same probability
of $E$.

Let $\mathcal L=\sum_iD_i$, with inverse zero on constants,
and put $P=\mathcal L^{-1}\sum_i D_i w_i$. Use the
[one-corner identity](Owner-Winding.md#moving-a-square-charge-to-one-corner)
with
$$
         v_j=\sum_iD_i\mathcal L^{-1}H_{ij}.
$$
Since $A_{ij}=4D_iD_jH_{ij}$ we have
$w_j-D_jP=4D_j v_j$, and
$\mathbb E |v|_2\le(\pi/2)\mathbb E|H|_2$ by the
[first moment cube bound](Cube-Winding.md#a-cube-estimate-for-forms).
Since $P$ is even, $u=\zeta\exp(\mathrm i P/2)$ is odd.
Its edge difference has absolute value bounded by
$$
              b_j(x)+2|v_j(x)|+2|v_j(x^j)|.
$$
To handle the translation in the last term, test against
$D\mathcal L^{-1}u$. Its Euclidean norm is bounded pointwise
by an absolute constant by the dual estimate of the same
cube bound, since $|u|\le1$. The absolute value of its
$j$th component agrees at $x,x^j$. Therefore
$$
 \begin{aligned}
  1-\Pr(E)&\le \mathbb E|u|^2
        =\mathbb E\langle D u,D\mathcal L^{-1}u\rangle\\
          &\ll\mathbb E|b|_2+\mathbb E|v|_2
         \ll \frac{\sqrt{n\Pr(E)+J}}{r}
                       +\frac{\sqrt{nJ}+J}{r^2}.
 \end{aligned}
$$
The inner product uses the real plane. For $\Pr(E)\le 1/2$
this proves (1). For larger probability it follows
from $r^2\le n$.
