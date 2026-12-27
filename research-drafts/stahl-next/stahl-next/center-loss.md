# Charging a surplus center to the losses through it

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

A strict improvement below 27 reduces to **at most three mark units**.
More precisely, take a palette attaining the least loss among the
allowed smaller orders and weights, breaking ties by least order and
then least mass. Assume its loss $D$ is at most 26. We allow the
weights to be required to fit below a given input under an injection,
as in the [leading coefficient problem](radius-core.md#residue-three).
Use base demand one. The [corrected order and mass test](radius-core.md#residue-three)
and the [eleven-point theorem](two-eleven.md#theorem) leave
$12\le n\le20$, $W\le5$, with $n\le16$ for $W=5$ and $n\le17$
for $W=4$. No color lies in a star. Enlarge all colors to maximal
intersecting families.

Write $h_x$ for the number of Hilton–Milner classes at $x$. At the
end of the reduction we also have
$$
 h_x\le e_x\quad(e_x>0),\qquad h_x\le1\quad(e_x=0).
$$

## A forced loss at each neighbor

This argument uses only minimality. It applies independently to
any saving and any constant loss threshold when the order is above
the fixed boundary for that saving. Let $P(S)$ denote the set of colors at $S$, and $D_x$ the sum of the
losses through $x$. Take a Hilton–Milner class $F$ at $x$ with
exception $E$. Then
$$
 |P(E)|\le1+e(E),\qquad
 P(E-v+x)\subseteq P(E)\quad(v\in E).
$$
The first inequality follows by replacing $F$ by a full star if its
exception is already paid without it. For the second use
[ordered repair](repair.md#one-exception) with losses. If another
color at $E-v+x$ lacks $E$, all its members missing $x$ meet $E$.
Add $E$ to it and drop its members disjoint from $E$. These all
contain $x$ and were absent from $F$. Filling $F$ to the star
compensates every deletion. The resulting star can be stripped,
contradicting minimality. The reasoning applies even when $x$ has
no mark.

Consequently each of these four neighbors of $E$ has deficit at
least $(e_x-e_v)_+$. On the other hand, if $h_x\ge e_x+1$, drop
exactly $e_x+1$ of those classes and restrict away from $x$. The loss would be
at most $D-D_x+e_x+1$, and the number of remaining colors is the
required one for the smaller problem. Therefore
$$
 \boxed{\quad h_x\ge e_x+1\quad\Longrightarrow\quad
 5e_x-W\ \le\sum_{v\in E}(e_x-e_v)_+\ \le D_x\le e_x .\quad}
$$
This holds for each exception at the center, without adding bounds
for overlapping neighbors. In particular $4e_x\le W$ there. When
$W\le3$, no marked point can be such a center. At every ordinary
center all losses avoid the center.

## One extra color

For every point we have $h_x\le e_x+1$. Otherwise delete it with
$e_x+2$ of these classes. That saves two colors and costs at most
$26+e_x+2\le33$ losses, contradicting [70](two-savings.md#theorem).
The proof of 70 uses just the preceding one-exception argument
under its own minimality hypotheses, independently of this step.
In particular ordinary centers are distinct. At a mark with
$h_x>e_x$ the neighbor inequality gives $4e_x\le W\le5$, so
$e_x=1$, $h_x=2$ and $D_x\le1$. Call this a repeated mark.

## Restricting the other classes

Delete the ordinary Hilton–Milner centers and their classes,
stopping at nine points. At most three exceptions survive, by
[charging a four-set of centers](center-graph.md#charging-a-site-to-four-classes).
Indeed a four-set of deleted centers with surviving exceptions
would be missed by these four classes and hence deficient, whereas
no loss meets any of their centers. Thus we incur at most **29**
losses on the retained ground, regardless of the original order.

For $m\ge9$ use the [Hilton–Milner and Han–Kohayakawa
bounds](../stahl-four/structural.tex)
$$
 M_m=\binom{m-1}3-\binom{m-5}3+1,\qquad
 K_m=3\binom{m-3}2+m-3.
$$
These apply also to restrictions of families of diversity at least
one and two respectively by the [diversity lemma](nonstar-ten.md#restriction-while-preserving-diversity).
We cannot reach nine, since
$126+56W-53(2+W)=20+3W$ gives at least 32 losses for $W\ge4$.
At $W\le3$ use the [nine-point bound](marked-nine.md#theorem)
of 30 instead.

We are left with $m$ points and $j$ marked Hilton–Milner classes.
The other $m-7+W-j$ colors were regular, with diversity at least
two. Their shortfalls from $K_m$, the shortfalls of the $j$ from
$M_m$, and all waste above demand have sum at most
$$
 B=j M_m+(m-7+W-j)K_m-\binom m4-W\binom{m-1}3+29.
$$
There are at least $r=(j-W)_+$ repeated marks. At each, every
exception of its two classes has weight at least three by the
neighbor inequality. In fact at most one of its four points is
ordinary. If the ordinary point exists, replacing it by the center
gives a deficient site. As $D_x\le1$, two such replacements must
give the same site.

## Five units

If a repeated mark exists there are either five units or fewer
marks. With five units each repeated mark has all but at most
one of the four other marks common to both its exceptions. This
follows from the replacement equality above, including the case
when one or both exceptions are entirely marked. Thus among any
$r$ repeated marks at least $\binom r2-r$ pairs have each point
in both exceptions of the other. With fewer than five marks,
there are at most three units that can repeat, so this lower
bound is nonpositive. For each such mutual pair, all extensions
by two ordinary points receive at least four incidences against
demand three. They are disjoint lists of sites for different pairs.
Hence
$$
 B\ge \max(0,\binom r2-r)\binom{m-5}2 .
$$
For $10\le m\le16$ and $0\le j\le\min(10,m-2)$ this fails
throughout. The [integer check](radius_core.py) also covers the
next case.

## Four units

A repeated mark forces three other marks in both exceptions,
so all four marks are units and every pair of repeated marks is
mutual. Now $B\ge\binom r2\binom{m-4}2$. For $10\le m\le17$
and $0\le j\le\min(8,m-3)$ the sole possibility is
$(m,j,B)=(11,5,0)$. All restricted classes have maximum allowed
size and there is no waste.

Let $x$ be the repeated mark. Its two exceptions consist of the
other three marks and one ordinary point each. In fact they are
the **same** exception. Each class pays at the four-set of marks.
The palette inclusion at its neighbor forces the other to serve
its exception too, and that other class has just one exception
off $x$. Write $y$ for the ordinary point in it, necessarily
retained since the class has size $M_m$.

On the six ordinary points other than $y$ take all triples with
$x$. These twenty sites need forty incidences. None has a loss
since the all-marked site already has one through $x$. Neither
repeated class serves them. The three other marked Hilton–Milner
classes serve at most three incidences in total.

Each of the three regular classes has size $K_{11}=92$ and
therefore three retained transversal pairs by the
[retained-pair theorem](retained-pairs.md#theorem). None of
those pairs lies in a tested site. Otherwise extend it to
$\{x,y\}$ with two ordinary points besides $y$. Both repeated
classes already pay there, contradicting zero waste. Each regular
class has at most seven members off its pairs since
$K_{11}-(\binom{10}3-\binom73)=7$. This gives at most
$3+3\cdot7<40$ payments and proves the theorem.
