# Payments through a pair of unit marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take maximal colors in a [minimum-mass first failure](heavy.md#theorem)
on $n\ge16$ points, with $m\ge10$ ordinary points and at least two
unit marks. Fix two of the units $a,b$. On sites $ab+J$ for
ordinary triples $J$ the demand is three. We bound both the
number of payments needed **outside** the transversal pairs
of their own color and the waste from forced payments exceeding
three. The bounds use the degree sequence of the same simple
ordinary graph $G$ that prices independent five-sets.

Let $q$ be the number of colors with transversal pair $ab$.
We have $q\le3$ since deleting both marks decreases the budget
by four and erases all those colors. Among the other colors
take one group per color consisting of the ordinary points
paired with $a$ or $b$ in its transversal graph. Omit empty
groups. Let $\eta_i$ count the groups containing $i$ and put
$r=\sum\eta_i$. Each $\eta_i\le4$ by the
[bound of two at each mark](thirtythree.md#zero-or-one-crossing-edge).
Group sizes are at most four since a
[marked Hilton–Milner center](repair.md#one-exception)
has no ordinary leaf.

Discard from $G$ all edges of colors with such a group, leaving
a graph $H$ with $e$ edges. Every discarded edge gives a payment
already counted by the group, by the star or triangle description.
No color forcing $ab$ has an ordinary edge. If $G$ has between
$\ell$ and $u$ edges, then
$$
                     (\ell-4r)_+\le e\le u .
$$
Indeed a group color has at most four ordinary edges. If $r$ is
truncated at $m$ use zero as the lower endpoint at $r=m$. Let
$X=\sum_i(\deg_G(i)-6)_+$ and take an upper bound $x$ on $X$.
The sum of the degrees in $H$ on any $s$ vertices is at most
$6s+x$. We may always cap $x$ at $2u$.

Write $f(J)$ for the number of colors forcing $ab+J$ by a
transversal pair. Thus
$$
 f(J)\le q+\sum_{i\in J}\eta_i+E(H[J]).
$$
The [integer routine](paired_marks.py) computes a lower bound $Z$
on $\sum_J(3-f(J))_+$. Every unit of this deficit must be paid
outside a forced pair. It also gives the following lower bound on
$\sum_J(f(J)-3)_+$,
$$
 V=\left[Z+(q-3)\binom m3
       +\frac r4\left(\binom m3-\binom{m-4}3\right)+(m-4)e\right]_+. \tag{1}
$$
Indeed total excess minus total deficit equals total forced
payments minus total demand. A group of size $j$ forces
$\binom m3-\binom{m-j}3$ payments, with the least average per
point at $j=4$. A star of $t\le5$ ordinary edges in $H$ forces
$t(m-2)-\binom t2\ge t(m-4)$ payments, and a triangle forces
$3(m-2)-2$.

## Counting the shortfall

For nonnegative integers $s,k$ write $B(s,k)$ for the minimum
sum of $\binom{a_i}2$ on $s$ nonnegative integers summing to $k$.
Balance the entries, taking $B(0,0)=0$. In computing $Z$ we may
truncate $r$ at $m$. All the bounds give zero there, and (1)
only weakens with this truncation.

**Three or two fixed payments.** With $q=3$ use zero. With $q=2$
keep $s=m-r$ points meeting no group. On them $H$ has at most
$g=\min(e,\lfloor(6s+x)/2\rfloor)$ edges. Every independent
triple needs a payment, giving
$$
             Z=\max_{0\le p\le s-2} \{P_3(s,p)-pg\}
$$
for integer $p$, using zero for $s<3$. Here $P_3$ is the
[balanced partition minimum](five.md#single-demand-certificates)
of $I_3+pE$.

**One fixed payment.** First ignore edges. The sum of
$(2-\sum_{i\in J}\eta_i)_+$ is minimized by balanced entries,
by convexity and pairing triples exchanged at the two entries.
The resulting entries are zeros and ones. An edge can remove at
most $m-2$ units, giving the lower bound
$$
               2\binom m3-r\binom{m-1}2+\binom r3-(m-2)e.        \tag{2}
$$

For another bound there exist disjoint sets $U,V$ of
$s=m-r+j$ unhit points and $c=r-2j$ points hit at most once,
for some $0\le j\le\lfloor r/2\rfloor$. Indeed take $j$ equal
to $r$ minus the number hit, capped at $\lfloor r/2\rfloor$.
If the cap binds, one can use a spare unhit point for $V$
when $r$ is odd.

Let $g$ count edges of $H$ within $U$, and $k$ edges from
$U$ to $V$. On triples in $U$ and triples with two points
in $U$ and one in $V$ the total deficit is at least
$$
 \left[2\binom s3-(s-2)g\right]_+
 +\left[c\left(\binom s2-g\right)-(s-1)k+B(c,k)\right]_+.      \tag{3}
$$
For the second term, at a vertex in $V$ with $i$ neighbors
in $U$ at least $\binom{s-i}2-g$ independent choices remain.
Sum and balance. Take zero if $s<2$. Minimize (3) over $j$
and $0\le g\le\min(\binom s2,e,\lfloor(6s+x)/2\rfloor)$.
For given $g$ the second term decreases weakly up to
$k=\min(sc,e-g,6s+x-2g)$, since the next increment in $B$
is at most $s-1$. Use the larger of this minimum and (2).

**No fixed payment.** The raw lower bound is
$$
            A=3\binom m3-r\binom{m-1}2-(m-2)e.
$$
Use $A_+$ for $r\le4$. Otherwise let $c$ count the points hit,
$s=m-c$ and $t$ the edges of $H$ incident with unhit points.
On triples entirely among the hit points the raw signed deficit
is nonpositive. Discarding them adds
$(r-c)\binom{c-1}2+(e-t)(c-2)$. On triples with one unhit point
and two hit points adjacent to it in $H$ the signed deficit
is at most $-1$. Each such triple gives another unit.
At least $(2t-6s-x)_+$ edges go between the two parts since
internal edges use two of the available degrees. Thus take the
positive part of the minimum of
$$
 A+(r-c)\binom{c-1}2+(e-t)(c-2)+B(s,(2t-6s-x)_+)
$$
over $\lceil r/4\rceil\le c\le r$ and
$0\le t\le\min(e,6s+x,s(m-1))$.

## Linking the two marks to their individual layers

For the aggregate calculation suppose **all $z$ marks are units**.
Write $r_a$ for the total size of the groups at mark $a$ on
its own, and $r_{ab}$ for $r$ above. Then
$$
 \sum_{a<b}(r_{ab}-20)_+\le(z-1)\sum_a(r_a-10)_+ .
$$
Indeed $r_{ab}\le r_a+r_b$. Also let $l_{ab}$ count group entries
at $a$ in colors forcing $ab$. Then $r_{ab}\ge r_a-l_{ab}$,
and likewise from $b$. Averaging the two inequalities gives
$$
 \sum_{a<b}(8-r_{ab})_+
 \le\frac{z-1}2\sum_a(8-r_a)_+ +\frac12\sum_{a\ne b}l_{ab}.   \tag{4}
$$
The last sum counts $k(t-k)$ per $M_{tk}$ and two per $D_2$,
zero otherwise. Neither inequality needs disjoint groups.

For nonnegative prices $Q,R,E,J,H,L$ take the minimum of
$$
 Qq+Rr+Ee+JZ+Y_2V+H(r-20)_++L(8-r)_+                         \tag{5}
$$
over $q,r,e$ in the indicated ranges. Here $Y_2$ prices
two-mark payments and $J$ is an additional price on unforced
ones. Taking $r=m$ for larger values remains valid, as $m\ge20$
in the application. Add the minimum once per unordered pair of
marks to the required bill. Pay $H,L$ by the two inequalities
above, and pay $Q,R,E$ by adding their prices to each color as
follows. Put $u=t-k$ and $a=\binom z2-\binom{z-k}2$.

| Color | Total $q$ | Total $r$ | Total $e$ |
|---|---:|---:|---:|
| $O_{tk}$ | 0 | $a$ | $u\binom{z-k}2$ |
| $M_{tk}$ | $k$ | $(z-1-k)u$ | 0 |
| $D_k$ | $\binom k2$ | $(a-\binom k2)u$ | $\binom u2\binom{z-k}2$ |

These counts follow by choosing which marked points in the color
are present in the pair. The other two terms in (5) are paid by
unforced memberships and forced excess on the two-mark sites.
For a direct check against triples run
`leancap-run python3 -B check_paired_marks.py`.
