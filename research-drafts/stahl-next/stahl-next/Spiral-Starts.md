# A whole antipodal geodesic of bad starting sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Linear cost along a prescribed geodesic

Let $k\ge3$ be odd and $m\ge10k+5$. In the Johnson graph of the
$m$-sets of $2m$ points, fix **any one shortest path to a
complement**. There is a binary antipodal coloring such that
from every vertex of this path, every shortest path to its
complement changes color at least $k$ times. The construction
also works at $m=34$, $k=3$.

In particular even for opposite endpoint colors, the sets failing
the [one-change test](Cut-Paths.md#relation-to-instability-in-consensus)
can contain an entire antipodal geodesic, hence a connected set
containing antipodes. This does not preclude a good start elsewhere.
The example applies to a prescribed geodesic in any one matching
cube and allows all Johnson exchanges on the paths being tested.

## A spiral on the plane of sums

List the departing points of the prescribed path, then the arriving
points, in the order of exchanges. Place them in this order at the
$2m$ equally spaced points of the unit circle in the complex plane.
Let $z(X)$ be the sum of the points in $X$. Complements negate the
sum. One exchange moves it by at most two. The prescribed vertices
are consecutive windows of size $m$, so by a geometric sum they
all have radius
$$
                      R=\frac{1}{\sin(\pi/(2m))}\ge\frac{2m}{\pi}.
$$

For $z(X)=r e^{i\theta}\ne0$ take the sign of
$$
                \sin\left(k\theta+\tfrac32 r+\varphi\right).
$$
Choose $\varphi$ avoiding zeros on the finite set of nonzero sums.
This is well defined and antipodal since $k$ is odd. At zero sums
color each complementary pair oppositely, arbitrarily.

## Two ways the phase must travel

Follow any $m$ exchanges to the complement from radius $R$.
Write $r_j$ for the successive radii. Put
$$
                   b=\sqrt{2km/3},\qquad a=b+2 .
$$
On each segment between consecutive sums where at least one
endpoint has radius at least $a$, the entire segment has radius
at least $b$. Lift polar angle continuously along any run of
such segments. The phase $F=k\theta+3r/2+\varphi$ has gradient
of norm at most
$$
           \sqrt{9/4+k^2/b^2}=\sqrt{9/4+3k/(2m)}<\pi/2.
$$
Here $k/m\le1/10$. Thus each phase step has absolute size
strictly less than $\pi$. On a run with $s$ sign changes, the
absolute difference of endpoint phases is less than $(s+1)\pi$.
Indeed the index of the open interval between successive multiples
of $\pi$ stays fixed or changes by one, changing just when the
sign does.

If every radius is at least $a$, the total angle difference
is an odd multiple of $\pi$. The endpoint radii agree, so the
absolute phase difference is at least $k\pi$, as required.

Otherwise take the prefix through the first vertex below $a$
and the suffix from the last such vertex. Their edge sets are
disjoint, and the bound on phase steps applies throughout both.
The sum of absolute endpoint differences of the radial terms
exceeds $3(R-a)$. The two absolute angular differences total at
most $2m/b$, since the gradient of polar angle has norm at most
$1/b$ along these segments. Consequently the two absolute phase
differences sum to more than
$$
        3(R-a)-2km/b \ \ge\ 6m/\pi-6-4\sqrt{3km/2}
                       \ >\ k\pi .                            \tag{1}
$$
If there were fewer than $k$ changes, there would be at most
$k-2$ since the endpoints are opposite. The two phase differences
would sum to less than $k\pi$, a contradiction.

For the last inequality use $4\sqrt{3km/2}\le3m/4+8k$ and
$\pi<22/7$. The difference from $k\pi$ is greater than
$$
                 \frac{51}{44}(10k+5)-6-\frac{78}{7}k>0 .
$$
At $m=34$, $k=3$, use $\pi<3.142$ and $\sqrt{153}<12.37$
directly in (1).
