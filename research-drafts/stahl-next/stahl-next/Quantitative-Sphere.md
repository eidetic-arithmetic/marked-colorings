# Quantitative antipodal collisions from almost exact products

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Qualitative version](Gaussian-Collision.md#rank-one-and-a-neighborhood-of-a-collision)

## A finite estimate

Give the unit two-sphere its usual metric and normalized area. Write
$\langle v_c\rangle=\sum_c p_c v_c$ for any finite list of weights $p_c\ge0$.
For smooth real functions $U_c$ put
$$
 d(z,w)=\langle |U_c(z)-U_c(w)|\rangle,\qquad
 S=\langle |dU_c|\rangle .
$$
The letter $d$ on a function denotes exterior differentiation. Suppose $0<x<1$ and
$$
 S\le S_0+S_1,\qquad \|S_0\|_{16}\le K,\quad \|S_1\|_2\le Kx^{32},
 \qquad S_0,S_1\ge0.                                               \tag{1}
$$
Suppose for each pair of readings $g=\langle a_c U_c\rangle$,
$h=\langle b_c U_c\rangle$, with constant coefficients of magnitude at most one,
there is a smooth real $P$ with
$$
                      \|g\,dh-dP\|_1\le K x^{32}.                 \tag{2}
$$
For instance this follows by summing the individual errors for $U_c\,dU_e$
with weights $p_c p_e$. For all sufficiently small $x$,
$$
                   \Pr_z[d(z,-z)<x/2]\ge c_K x^{16/7}.            \tag{3}
$$
All constants and the threshold depend only on $K$.

There is no degree bound or hypothesis on the values of the functions.
The point is that **signed** winding on small source faces suffices.
We do not need small absolute Jacobian, which does not follow directly from (2).

## Smoothing by rotations

Set $s=x^{32}$. Average over rotations $R$ of angle at most $s$ with
normalized restricted Haar measure, writing bars for this average of
pullbacks. The distribution of $Rz$ has density $O(s^{-2})$ uniformly in $z$.
Indeed the rotation ball has volume comparable to $s^3$ in the smooth
three-dimensional group. Each fiber of $R\mapsto Rz$ meets it in an arc
of length $O(s)$ at most, since any two rotations there differ by a rotation
of angle at most $2s$ around $z$. Haar measure disintegrates into uniform
circle measure over uniform area.

For the smoothed family $\bar U$ define $\bar d$ by its values and $\bar S$
by its derivatives. We have
$$
 \|\bar S\|_{16}\le C,\qquad \|\bar S\|_\infty\le C s^{-1/8},\qquad
 \int\langle |U_c-\bar U_c|\rangle\le Cs.                           \tag{4}
$$
Here and below $C$ may depend on $K$. Indeed the speed is bounded by the
rotation average of $S$. The $S_0$ part has sixteenth norm at most $K$
and supremum $O(s^{-1/8})$ by the density bound and Hölder. The $S_1$
part has supremum $O(s^{-1}\|S_1\|_2)=O(1)$. Integrating along the path
of rotations about the same axis from the identity to $R$ proves the
last bound, since the path speed is at most $s$ over unit time and the
sphere measure is invariant. This argument also gives
$\|g\circ R-g\|_2\le Cs$ for any reading.

For any two smoothed readings $u=\bar g,v=\bar h$ we therefore have
$$
                 \omega=u\,dv-d\bar P,\qquad \|\omega\|_1\le Cs.  \tag{5}
$$
Indeed average (2) after pullback. The product correction is the average of
$(\bar g-g\circ R)d(h\circ R)$, of first norm $O(s)$ by Cauchy–Schwarz
and (1). The common modulus
$$
                \bar d(z,w)\le C\,\operatorname{dist}(z,w)^{7/8}  \tag{6}
$$
follows from Morrey's inequality applied to the reading with coefficients
the signs of $\bar U_c(z)-\bar U_c(w)$. Its gradient is bounded by $\bar S$.

Take a net of radius $a x^{8/7}$, with a sufficiently small fixed $a>0$
depending only on $K$. Write $z_j$ for its points and $l$ for their number.
We can take $l\le C x^{-16/7}\le Cx^{-5/2}$. Keep just the $l$ readings
$$
       u_j=\langle\operatorname{sign}(\bar U_c(z_j)-\bar U_c(-z_j))
                       \bar U_c\rangle .
$$
At $z_j$ the antipodal difference of $u_j$ equals $\bar d(z_j,-z_j)$.
By (6), choosing $a$ small enough gives for every $z$
$$
        \bar d(z,-z)\le \max_j |u_j(z)-u_j(-z)|+x/16.              \tag{7}
$$

## A grid on the one-skeleton

Use the three scales
$$
             H=x/128,\qquad \tau=x^{11},\qquad t=x^{19}.
$$
Triangulate the sphere into $O(\tau^{-2})$ disks of diameter and boundary
length $O(\tau)$, for example by subdividing and radially projecting
cube faces. Rotate this triangulation uniformly. There is a rotation with
$$
   \sum_F\int_{\partial F}\bar S^{16}\,dl\le C/\tau,\qquad
   \sum_{j<k}\sum_F\int_{\partial F}|\omega_{jk}|\,dl
                            \le C l^2s/\tau,                      \tag{8}
$$
where $\omega_{jk}$ is (5) for $u_j,u_k$ chosen before rotation, and
$dl$ is arclength. This follows from the means and Markov's inequality.
Write $b_F=\int_{\partial F}\bar S\,dl$. Then
$$
 \sum_F b_F\le C/\tau,\qquad \sum_F b_F^3\le C\tau,\qquad
                        \max_F b_F\le C\tau^{7/8}.
$$
For the second estimate use $b_F^3\le C\tau^2\int_{\partial F}\bar S^3\,dl$
and Hölder on the union of the boundaries with multiplicities. The last
estimate also follows from (8) by Hölder. Thus each coordinate has
boundary oscillation less than $H/4$ for small $x$.

Use independent uniform shifts modulo $H$ of the grids of interval
boundaries in each coordinate. We show that all three of the following
properties hold simultaneously for some shifts.

1. On each $\partial F$ at most two coordinates come within $t$ of
   their respective boundaries, even if at different points.
2. No projection $(u_j,u_k)(\partial F)$ comes within $2t$ of a grid
   vertex in that plane.
3. The winding of each of these projected loops about each such grid
   vertex is zero.

For the first property, the probability of failure is bounded by
$$
    C l^3 H^{-3}\sum_F(b_F+t)^3
           \le C x^{-21/2}(\tau+t^3\tau^{-2})=o(1)
$$
by independence across coordinates. For the second, a curve of length
$O(b_F)$ has a $2t$-neighborhood of area $O(tb_F+t^2)$ by covering
consecutive arcs of length at most $t$ by disks. The expected number of
grid vertices there is this area divided by $H^2$. Thus failure costs
at most
$$
          C l^2 H^{-2}(t/\tau+t^2/\tau^2)=o(1).
$$

## Winding with a smoothed pole

Fix $j<k$, write $u=u_j,v=u_k$ and $T=(u,v)$. Take a smooth nonnegative
kernel $\chi_t$ supported in the disk of radius $t$ in the plane, of
integral one, obtained by scaling a fixed kernel. At $y\in\mathbb R^2$ put
$$
                 I_F(y)=\int_F\chi_t(T-y)\,du\wedge dv .
$$
If the disk about $y$ misses $T(\partial F)$, this is exactly the winding
number about $y$, with the boundary oriented by $F$. Indeed the planar
one-form of a unit turn about a pole $b$ is
$d\arg(\,\cdot-b)/(2\pi)$. Its distributional exterior derivative is
unit mass at $b$, by Stokes on the complement of a small disk. Average it
with pole density $\chi_t(b-y)$ to get a smooth primitive of the kernel
area form. Stokes after pullback gives the average winding, constant
throughout the disk.

By (5), $du\wedge dv=d\omega_{jk}$. Integrate by parts on $F$, then
integrate the absolute bound over all $y$. Since $\int|\nabla\chi_t|=O(1/t)$,
$$
        \int_{\mathbb R^2}|I_F(y)|\,dy\le
          \int_{\partial F}|\omega_{jk}|\,dl+
              \frac Ct\int_F \bar S|\omega_{jk}| .
$$
The sum of $|I_F|$ over all grid vertices has expectation $H^{-2}$ times
this integral. By (4), (5) and (8), the expectation summed over all faces
and pairs is at most
$$
            C l^2 H^{-2}\big(s/\tau+s^{7/8}/t\big)=o(1).
$$
Whenever property 2 holds and property 3 fails this sum is at least one.
Together the three estimates prove existence of the shifts.

## Filling in the graph

On the one-skeleton round each coordinate to its interval center outside
the closed strips of width $t$ on each side of the boundaries. Inside
a strip interpolate linearly between the two centers. Property 2 keeps
the result in the grid graph of centers and their nearest-neighbor
edges. On the boundary of a face at most two coordinates can vary after
rounding, by property 1. Each can reach only the two centers adjacent
to one grid boundary by the oscillation bound.

Thus the rounded boundary loop lies in a point, a segment or a square
perimeter. In the last case its winding around the center is zero.
Indeed this center in the two varying coordinates is the grid vertex
of property 3. The straight homotopy from the original projection to the
rounding avoids that vertex because rounding preserves the sign of each
coordinate relative to the corresponding boundary, including equality.
The loop therefore extends over the face in the same perimeter. For
example lift the circle parameter along the loop and extend the resulting
periodic real function to the disk. The other cases extend immediately.

This gives a continuous map into a finite graph, within $2H$ in each
coordinate of the original readings. Indeed every value in a filling
is at most $H$ from the corresponding boundary readings before rounding,
and (6) bounds oscillation on the entire face by $C\tau^{7/8}<H$.
The sphere lifts through the universal covering tree of the image
component. Its compact lifted image lies in a finite subtree since the
graph is finite. Embed this subtree in the plane and apply Borsuk–Ulam.
At the resulting antipodal pair all the rounded coordinates agree, so
(7) gives $\bar d(z,-z)\le 4H+x/16$ there. By (6) the distance remains
less than $x/4$ throughout a ball of radius $c x^{8/7}$. By (4), replacing
$\bar U$ by $U$ at both ends can cost $x/4$ or more only on a set of
area $O(s/x)=O(x^{31})$. The ball has area at least $c' x^{16/7}$,
proving (3).
