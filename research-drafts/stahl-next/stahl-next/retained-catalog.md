# Completing a large class with an avoidance requirement

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A witness survives restriction

Let $F$ be an intersecting family of four-sets of diversity at
least two. Suppose $F$ contains a member disjoint from $H$. On
any subset $U$ containing $H$, with $|U|\ge8$ and $|U-H|\ge6$,
there is a maximal intersecting family of diversity at least two
containing $F[U]$ and still having a member disjoint from $H$.

Delete one point $z\notin H$ at a time. Call the ground after a
single deletion $U$ and fix a witness $W\in F$ disjoint from $H$.
If diversity survives the step, retain $W$ or, if $z\in W$, extend
$W-z$ in $U-H$. All old members in $U$ meet it.

Otherwise at some $u\in U$ there are just $h=0$ or 1 retained
exceptions off $u$. Keep those and take the traces of $2-h$
old exceptions using $z$, including $W$ if it is such an exception.
As in [the diversity lemma](nonstar-ten.md#restriction-while-preserving-diversity),
give all these triples extensions avoiding $u$ and containing a
common $y$. Choose $y$ in $U-H-u$. For a triple missing $y$ the
extension is fixed, and collision with a retained exception rules
out at most one choice of $y$ altogether. Distinct triples missing
$y$ give distinct extensions. For triples containing $y$ extend
last, keeping all exceptions distinct. Even for the trace of $W$
there are at least two choices in $U-H-u$ outside the triple, with
at most one collision to avoid.

Take those two exceptions and all sets through $u$ meeting both.
The exceptions intersect and every retained member through $u$
meets them. For any $v\ne u$ choose a point other than $v$ from
each exception and include $u$. This gives at least two four-sets
avoiding $v$, so the diversity is still at least two. If $W$
used $z$ and $u$, extend $W-z$ in $U-H$ to include $y$. This
meets each new exception at $y$ and the retained one, if present,
already on $W-z$. All other cases retain the witness or its
chosen extension. Enlarge to maximality to finish.

In a [minimal improvement](two-loss.md#theorem) with one mark $x$,
suppose a Hilton–Milner color at $x$ has exception $A$. Put
$H=A+x$. [Ordered repair](center-loss.md#a-forced-loss-at-each-neighbor)
makes this the only color on each four-subset of $H$. Every other
class has a member disjoint from $H$. Otherwise transfer $A$ to it
and turn the first color into a star. Indeed all deleted members of
the receiving class would contain $x$ and avoid $A$, so the new
star compensates. This [preserves smaller traces](three-loss.md#theorem)
as well. Since $H$ survives the ordinary center deletions, all
regular classes may be completed with witnesses simultaneously.
In particular **none of their completions pays any site in $H$**.

## How far the large lists have to reach

By the [two remaining orders](independent-gain.md#theorem) take
$m=12$ or 13 after ordinary center deletion. Let $w$ be the mass
and $j$ the number of remaining Hilton–Milner classes, so
$0\le j\le w\le1$. We have $k=m-7+w-j$ regular classes. Complete
them preserving diversity at least two and, if $j=1$, the witness
above. The completions must pay at least
$$
 T=\binom m4+w\binom{m-1}3-jM_m-29,\qquad
 M_m=\binom{m-1}3-\binom{m-5}3+1 .
$$
When $j=1$, set all demand in $H$ to zero after crediting the
known color, with four forced losses and budget 25 elsewhere.
This gives the same $T$.

Take classes by [largest gain on the remaining support](one-eleven.md#selection-and-two-stopping-rules).
With $i$ choices made, each of size at most
$K_m=3\binom{m-3}2+m-3$, the next must gain at least
$\lceil(T-iK_m)/(k-i)\rceil$. Stop with two colors left.

| $m$ | $w$ | $j$ | $k$ | $T$ | Lower bound through the last selection |
|---|---|---|---|---|---|
| 12 | 0 | 0 | 5 | 466 | 81 |
| 12 | 1 | 0 | 6 | 631 | 94 |
| 12 | 1 | 1 | 5 | 500 | 89 |
| 13 | 0 | 0 | 6 | 686 | 90 |
| 13 | 1 | 0 | 7 | 906 | 109 |
| 13 | 1 | 1 | 6 | 741 | 102 |

For the unmarked rows we sharpen the last step. A regular
completion with fewer than three pairs has size at most 107 or
130 respectively by the [pair bounds](retained-pairs.md#theorem).
Two classes with at least three pairs each overlap on at least
nine members. For disjoint supports combine three edges from each
in all nine ways. Otherwise two edges share a vertex, giving at
least $m-3$ common extensions.

* At twelve the first two cover at most $\max(117+107,234-9)=225$.
* At thirteen the first three cover at most 417. With at least two
  classes having fewer than three pairs the sum is at most 405.
  With just one, subtract nine from 420. With none, the three
  overlaps sum to at least 27. Their cost in excess is at least
  two thirds of this, even counting a triple membership.

Dividing what remains by three gives the stated bounds.

For the [stronger test](retained-search.md#deleting-a-point-before-placement)
at twelve with $w=1,j=0$, use loss 32 instead. The target is
628, and even after three classes the next lower bound is
$\lceil(628-351)/3\rceil=93$. The same list suffices.

## Generating the lists

Use [large_eleven.py](large_eleven.py) with cutoff 81 or 90. The
[eleven-point proof](eleven.md#all-large-nonstars) applies with
the following parameters. The bound 64 at covering number four
is independent of order.

For a pair take all $\binom{m-2}2$ extensions. The larger triple
link on $m-2$ points has size at least 18 in both cases. For a
transversal triple write $r=m-3$. The three quantities
$h(P)=|P|+|E(P)|$ sum to at least the cutoff minus $r$.
The largest is at least 24 or 27. To determine the minimum $|P|$,
take the two-shadow of the first $|P|$ sets of size $r-3$ in
colex order, using [Kruskal–Katona as at eleven](eleven.md#a-transversal-triple).
Its complement among pairs bounds $|E(P)|$ above. The first
possible $|P|$ is 16 or 18. Use this threshold when growing
$J=I(P)$ by closure, then require the other two sides together
to supply the cutoff minus $r+h(P)$.

| $m$ | Cutoff | Pair states | Primary triple links | Types with a pair | Types with covering number three |
|---|---|---|---|---|---|
| 12 | 81 | 1,601 | 178 | 272 | 6 |
| 13 | 90 | 1,893 | 176 | 700 | 21 |

The counts include one Hilton–Milner type at each order. Delete
that type for regular placements. The checks of intersection,
maximality and covering number are on the full labeled ground.
Run `leancap-run python3 -B large_eleven.py /tmp/classes12 81`
or `leancap-run python3 -B large_eleven.py /tmp/classes13 90`,
choosing fresh output paths.
