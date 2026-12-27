# Repeated groups and edge colors on triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Use the [pair-of-marks setup](paired-marks.md#result) with
$m\ge13$ ordinary points. There are $q\le3$ fixed payments on
every triple, groups of sizes at most four with total size $r$
and hit counts $\eta_i\le4$, and a simple graph $H$ with $e$
edges. The group colors, fixed payments and edge colors are
disjoint. Each ordinary edge color is a star with at most five
edges or a triangle. Count one payment on a triple per group
it meets and per edge color it contains. Let $F,V$ be the sums
of the deficit below three and the excess above three. We give
two improvements over the earlier calculation.

* [Repeated hits and triangles](#repeated-hits-and-triangles)
  give a lower bound $Z$ for $F$.
* [Color counts](#several-hits-of-one-color) give a second
  lower bound $A+J$ for $F$ for $r<m$, where $J$ has a simple
  sum over all marked pairs. The two bounds can be used
  [at once](#pricing-the-two-bounds).

In a first failure take $x$ bounding the sum of the positive
parts of the ordinary degrees minus six. Thus on $s$ points
the degrees of $H$ total at most $6s+x$. For independent checks
run `leancap-run python3 -B check_pair_overlap.py`.

## Repeated hits and triangles

First count a payment for every hit and every edge, even if
they have the same color. This only decreases the deficit.
Use [the earlier four cases](paired-marks.md#counting-the-shortfall)
with $r$ truncated at $m$, changing two of them as follows.

**No fixed payments.** When $r\ge5$, in the minimum over
$c$ hit points and $t$ edges touching the $s=m-c$ unhit points,
put $j=r-c$. Add
$$
 \binom s2(r-3c)_+
 +s\begin{cases}
       \binom j2 &j\le c,\\
       j(c-1)-\binom c2 &j>c .
     \end{cases}                                             \tag{1}
$$
Indeed a triple with one hit point $v$ has excess at least
$(\eta_v-3)_+$. With two hit points $v,w$ it has excess
at least $(\eta_v+\eta_w-3)_+$. Sum over pairs of hit points
and balance their positive entries to minimize this last sum.
Exchanging a unit from a higher to a lower entry differing
by at least two cannot increase the sum, by convexity with
each third point fixed. The balanced sum gives the second
term in (1). The previous correction for an unhit point
adjacent to both $v,w$ still adds one. Two such edges give
at least one more unit of excess even for $\eta_v=\eta_w=1$.
The previous count on triples with three hit points is
unaffected.

**One fixed payment.** In the first positive part of
[inequality (3)](paired-marks.md#counting-the-shortfall) add
the following quantity, with $s$ unhit points and $g$ edges
among them. Set it to zero for $s<3$. For $2g=ds+j$ with
$0\le j<s$ use
$$
             \max\left(0,\left\lceil
                \frac{sd^2+j(2d+1)-sg}{3}\right\rceil\right).
$$
Every triangle there wastes one edge payment. On each edge
$uv$ there are at least $d_u+d_v-s$ common neighbors in the
induced graph. Summing and balancing the degrees gives the
displayed lower bound for its triangle count.

The function [`shortage`](pair_overlap.py) returns $Z$.
For $r=m$ all four cases give zero, so larger $r$ can still
use this truncation. The previous [excess formula](paired-marks.md#result)
with $Z$ inserted gives a lower bound $V_0$ for $V$.

## Several hits of one color

For each group of size $i$ count $\binom i2$ pairs and let $S$
be the sum. Write $D$ for the sum over colors on the edges
of $H$ of $2u-\binom u2$ for a star of $u$ edges, or four
for a triangle. Thus the total number of payments from
edge colors is $(m-4)e+D$. Put
$$
                  J=10S-D,\qquad -2e\le J\le15r .
$$
For $r<m$ put
$$
 A=(3-q)\binom m3-r\binom{m-1}2-(m-4)e
   +\mathbf1_{q=1}\left[\binom r3-(10+r-m)_+\lfloor3r/2\rfloor\right].
$$
Then $F\ge A+J$.

In fact the total group payments are
$$
             r\binom{m-1}2-(m-2)S+\sum_i\binom i3 ,
$$
summing over groups. The correction subtracted from the first
term is at least $10S$ since $m\ge13$. This proves the claim
by signed deficit for $q\ne1$.

For $q=1$ first ignore the edges. As in the
[balancing argument for groups](laminar.md#the-other-unit-layers)
moving an occurrence of a repeated point to an unused one
does not increase total deficit. The proof pairs triples
interchanged by the transposition and uses convexity of
the deficit as a function of service. So take disjoint groups.
With each group replaced by singletons the deficit is
$2\binom m3-r\binom{m-1}2+\binom r3$. Restoring the groups
adds at least $(m-r)S$ from triples with two points of
one group and an unused point. Since $S\le\lfloor3r/2\rfloor$,
even after subtracting all edge payments this gives $A+J$.

For $z$ unit marks, the [sum of $J$ over all pairs](pair_overlap.py)
has the following contribution per class, $u=t-k$.

| Class | Contribution |
|---|---:|
| $O_{tk}$ | $-\binom{z-k}2(2u-\binom u2)$ |
| $M_{tk}$ | $10(z-1-k)\binom u2$ |
| $D_k$ | $10k(z-k)\binom u2-\binom{z-k}2(2\binom u2-2\mathbf1_{k=0})$ |

Indeed group colors are exactly those with a nonempty group
that do not force the pair itself. Ordinary edge colors remain
only when neither mark belongs to their marked leaves or
triangle vertices.

## Pricing the two bounds

Take a deficit price $P$ and a discount rate $0\le b\le P$.
For $r<m$ set $Z'=\max(Z,A-2e)$ and $K=\min(15r,Z'-A)$.
Then
$$
                      PF-bJ\ \ge\ PZ'-bK.                      \tag{2}
$$
For $J\le K$ use $F\ge Z'$. Otherwise $K=Z'-A$ and
$F\ge Z'+J-K$. For $r=m$ use $Z'=0$, $K=15m$.
When $r>m$ truncating the price on $r$ itself at $m$
still works if that price is at least $15b$. This pays
for the possible further discount $15b(r-m)$.

Thus in the [pair minimum](paired-marks.md#linking-the-two-marks-to-their-individual-layers)
use $PZ'-bK$ for the deficit term and the same excess price
times $V_0$. Deduct $b$ times the table entry from each class
bill. The [direct checks](check_pair_overlap.py) use 129,024
five-point instances, 1,584 grouped samples and 286 class totals.
For smaller grounds replace ten by $\min(10,m-3)$ throughout
the discount and its correction.
