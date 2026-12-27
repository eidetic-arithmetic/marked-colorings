# Keeping prescribed colors on a matching cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A checkerboard geodesic of bad starts

In [the spiral example](Spiral-Starts.md#linear-cost-along-a-prescribed-geodesic)
one can additionally prescribe the **entire transversal cube** of
the matching of the geodesic to have checkerboard colors.

More precisely let $k\ge3$ and $m\ge20k+56$ both be odd. Fix a
perfect matching, prescribe either checkerboard coloring on all
its transversals and choose any antipodal geodesic within this cube.
There is an antipodal extension to all $m$-sets such that from
**every vertex on the chosen geodesic**, every Johnson geodesic to
its complement has at least $k$ changes.

More generally one can prescribe colors on any complement-closed
collection $U$ of vertices containing that geodesic, provided that
the prescription is antipodal and changes color on every Johnson
edge in $U$. For transversals each such edge changes one bit,
and odd $m$ gives antipodality.

## The effect of changing the colors

Use [the same circle placement](Spiral-Starts.md#a-spiral-on-the-plane-of-sums),
but with $\ell=k+2$ and phase
$$
                        F=\ell\theta+3r/4+\varphi.
$$
Use the spiral sign except on $U$, where we keep the prescribed
signs. Set $b=\sqrt{4\ell m/3}$ and $a=b+2$. As before, whenever
at least one end of a step has radius at least $a$, continuous
lifting on its segment gives an absolute phase increment less
than $\pi/2$, since
$$
         \|\nabla F\|\le\sqrt{9/16+3\ell/(4m)}<\pi/4.
$$

On any run of these steps put $J=\lfloor F/\pi\rfloor$ along the
lift. We claim that a run having $s$ changes of the **actual**
colors satisfies
$$
                        |J_{\rm end}-J_{\rm start}|\le s+2.       \tag{1}
$$
Between consecutive visits outside $U$, let the gap be $L$ steps
and let $c$ of them change color. The absolute difference of indices
is at most $\lceil L/2\rceil$ by the phase bound. It has parity $c$
because the two ends use spiral colors. Also $c\ge L-2$ since all
interior vertices lie in $U$. For $L=1$ the parity suffices to
bound the index difference by $c$, and for $L\ge2$ use
$\lceil L/2\rceil\le L-1$ and parity. An initial or final gap of
$L\ge1$ steps has at least $L-1$ actual changes, so costs at most
one extra index. If the whole run lies in $U$ every step changes
color. This proves (1).

## Applying the phase bound

For a path starting on the prescribed geodesic, suppose there are
at most $k-2$ changes. If all radii stay at least $a$, the total
phase difference is an odd multiple of $\ell\pi$ so the index
difference contradicts (1). If a radius drops below $a$, take the
same prefix and suffix as in the
[two-run argument](Spiral-Starts.md#two-ways-the-phase-must-travel).
By (1) the sum of absolute phase differences on these runs is less
than $(k+4)\pi$. But it exceeds
$$
       \tfrac32(R-a)-2\ell m/b
          \ \ge\ 3m/\pi-3-4\sqrt{3\ell m/4}
          \ >\ (\ell+2)\pi .
$$
Indeed $4\sqrt{3\ell m/4}\le3m/8+8\ell$ and
$m\ge20\ell+16$. With $\pi<22/7$ the difference in the last
inequality exceeds
$$
          \frac{51}{88}(20\ell+16)-3-8\ell
                           -\frac{22}7(\ell+2)>0 .
$$
Since $\ell+2=k+4$, this too is impossible. Antipodality makes
the number of changes odd, giving the result.
