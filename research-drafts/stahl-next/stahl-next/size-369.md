# The two highest exception degrees at size 369

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be any intersecting family of $f\ge369$ five-sets on
thirteen points. At a point $x$ of maximum degree write $H$ for
the $g$ members missing $x$. Then **$g\le120$**. There is a
pair in **all but one** member of $H$ or a stronger conclusion,
apart from two alternatives.

* There may be at most thirteen exceptions, with no assertion
  about a pair.
* For $14\le g\le16$ the exceptions may all contain one of
  two specified four-sets instead.

For $17\le g\le22$ or $g\ge38$ we obtain a **common pair**.
The table actually forces
$$
   g\in[0,43]\ \cup\ [56,64]\ \cup\ [77,120].
$$
The two-four-set alternative occurs even at
[size 376](size-375.md#theorem). There is no maximality assumption.

Run `leancap-run python3 -B size_369.py`. The [checker](size_369.py)
combines the [two-point shadow](thirteen.md#forcing-two-or-three-frequent-points)
with a test of the maximum degree on **both** distinguished
points. By fixing their codegree, it obtains the exact codegree
sum for pricing the ten other points.

## Bounds at the center

Write $K(a,k,i)$ for the Kruskal–Katona lower bound on the
$i$-shadow of $a$ distinct $k$-sets. Let $D$ be an upper
bound for $495-f+g$, the number of absent four-sets through
$x$. We have $K(g,7,4)\le D$ by taking complements off $x$.
For a point of degree $v$ in $H$ set
$$
 A(v)=\max(K(v,7,4),K(g-v,6,4)),\qquad
 h(v)=K(g-v,6,3).
$$
At least $A(v)$ absences avoid the point, and at least $h(v)$
contain it. As in [the degree test](size-375.md#using-the-maximum-degree-twice)
keep only $A(v)+h(v)\le D$ and $v+A(v)\le330$. In particular
$v\le120$ since $121+K(121,7,4)=351$.

For $g\ge161$ the maximum whole degree $f-g$ is at most
$495-K(161,7,4)=208$. Every whole degree is at least $f-288$
by the [twelve-point diversity bound](thirteen.md#excluding-high-diversity).
When $g\le167$, use the exact $D=495-f+g$. Every allowed
$v$ gives whole degree at least $v+f-g-330+A(v)\ge90$.
Use 90 throughout this range, including at $x$. For each
$161\le g\le8\cdot495/13$ and
$369\le f\le\min(495,495+g-K(g,7,4))$ require $13(f-g)\ge5f$.
The [variance bound with the exact remainder](size-375.md#using-the-maximum-degree-twice)
at upper endpoint $f-g$ and the indicated lower endpoint excludes
each surviving pair. This is `high`.

## Testing both largest degrees

For $23\le g\le160$ take $D=g+126$. Choose two points $y,z$ of
largest degrees $d\ge b$ in $H$ and fix their codegree $r$.
Write $a=d-r,c=b-r,u=g-d-b+r$. All are nonnegative. Among
four-sets at $x$ split the available members according to
their intersection with $\{y,z\}$. The four capacities are
$$
\begin{aligned}
 N&=210-\max(K(r,7,4),K(a,6,4),K(c,6,4),K(u,5,4)),\\
 Y&=120-\max(K(c,6,3),K(u,5,3)),\\
 Z&=120-\max(K(a,6,3),K(u,5,3)),\\
 B&=45-K(u,5,2).
\end{aligned}
$$
Here $N$ avoids both, $Y,Z$ use just the indicated point, and
$B$ uses both. For each part, members of $H$ avoiding its fixed
points forbid disjoint completions among the other ten. Take
the largest shadow lower bound from the applicable types in $H$.

Require $N+Y+Z+B\ge495-D$. Moreover
$$
                        d\le N+Z,\qquad b\le N+Y .
$$
Indeed the number of members through $y$ missing $x$ cannot
exceed the number through $x$ missing $y$, and likewise for
$z$. These extra tests are in `joint`.

Now each of the ten remaining points has degree $v\le b$ in
$H$. Write $w$ for its codegree with $z$. Then
$$
       \sum v=5g-d-b,\qquad \sum w=4b-r,\qquad
       \sum h(v)\le4D-h(d)-h(b).
$$
The last inequality counts the four incidences of each absent
four-set. Generate possible $(v,w)$ by the one-point bounds,
the ranges from these degree sums, and the same four-part
shadow test at $z$ and this point, using only its total
forbidden count. Repeat with $y$ as reference, still bounding
every remaining degree by the smaller of the top two.

For any coefficients $p,q$ the sum of $pv-qw$ is at most ten
times its maximum on the pool. Likewise the sum of
$h(v)-pv-qw$ is at least ten times its minimum. Apply these
necessary inequalities using `RATIOS` and `SLOPES` in `price`.
There are **74** surviving comparisons with $r=g$ and **21**
with $r=g-1$, the latter only at $g\le37$. None has $g>120$.

## Short lists

For $14\le g\le22$ use the [greedy prefix search](size-375.md#the-lower-range)
at limit 126, testing a pair with one outlier for $g\le16$ and
a common pair otherwise. Also accept a cover by two four-sets,
which has room for at most sixteen distinct exceptions. In
order of $g$ the prefix counts are

`94055, 156852, 161325, 346166, 261979, 357363, 352822, 508576, 553770`.
