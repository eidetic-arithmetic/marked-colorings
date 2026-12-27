# Using a unit shared by two blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The shared point

In a minimum-mass saving for $1+e(S)$ on five-sets choose
maximal classes. Suppose all but at most one mark are units.
Choose one
Hilton–Milner class $H_x$ at each of some marked centers $x$,
with six-point block $B_x$ and exception $E_x=B_x-x$.
All points of these blocks are marked and the full palettes
on $B_x-i$ for units $i\in B_x$ are identical by
[one-exception repair](repair.md#one-exception).
Write $L_B$ for this common palette.

Suppose $y$ is a further unit in two such blocks $B,C$ with
$$
                         3\le |B\cap C|\le4.
$$
Suppose a class $F_y$ has every exception at $y$ through
a four-set $Q_y$ off $y$. Then **$Q_y$ misses both blocks**.
Indeed the class serves every site through $y$ meeting $Q_y$.
If $Q_y\cap B\ne\varnothing$, then $F_y\in L_B$, by taking
a unit deletion keeping $y$ and a point of the intersection. So
$Q_y\subseteq B-y$. Consequently it meets $C$ too, putting
$Q_y$ inside $(B\cap C)-y$, impossible.

## Two variations on the three-mark price

In the [three-mark problem](three-marks.md#theorem) on $m\ge13$
ordinary points with three marks $T$ of arbitrary nonnegative
integer weights, the price $m-5+W$ persists in either case.

1. Omit the sites with one mark at any **three** specified
   ordinary four-sets.
2. Omit every extension of either of **two** four-sets, each
   consisting of a mark and an ordinary triple.

Indeed the ordinary choices and all top sites (those containing
$T$) are intact. With $p=m-8$ we have $|P(E)|\le p+1$ on
pairs, $p+2$ on singletons and $p+3$ in total by
[palette growth](three-marks.md#the-last-two-palette-bounds)
in a saving. Use the [group signs](sink-blocks.md#the-group-signs).
For each four-set in the first case take its single ordinary
trace $D$. For each in the second case use one symbol for
all ordinary traces $D$ of its extensions. These are the triple
itself and the triple with another point. The positive sign
is allowed if $A\subseteq D$ and $B\cap D=\varnothing$
at a face $(A,B)$, with the negative by reversal. In the
first case no symbol has both signs at a nonempty face.
In the second case both signs require each side to have size
at most one.

With a side of size at least two use a cone for any group
sign. At other faces in this range the
[column comparisons](sink-blocks.md#comparing-the-columns)
apply. Indeed at sizes four and three all sites on the exact
traces compared are intact. Every four-set still has a triple
with $K_1$ intact since at most two triples are affected.
The [dimension checks](sink-blocks.md#filling-the-cells)
therefore apply through total size three. At sizes two and
one the common lists have at most $p+2+1+2=p+5$ names even
with $*$ and two double signs. The total target has at most
$p+3+1+3=m-1$ symbols, proving both assertions.

## Paying the losses of earlier erasures

Keep at most one nonunit mark. Let $Y$ be the marked points outside
the chosen Hilton–Milner centers. Assume every $E_x$ contains
at least three points of $Y$. Choose units $I\subseteq Y$ of size
at most three leaving $T=Y\setminus I$ of size three.
Suppose at each $i\in I$ we have a maximal class $F_i$
with four-set $Q_i$ as above, satisfying

* $Q_i$ misses $Y$,
* for every $B_x$ containing $i$, $Q_i$ misses $B_x$,
* every $B_x$ meets $I$.

**This is impossible at $n\ge16$.** The classes are distinct.
Indeed full pairs through one center give sites missing any
other specified center and failing to contain its prescribed
trace. For a Hilton–Milner class one can use any point of its
exception to obtain such a full pair.

Erase all chosen Hilton–Milner classes with their units,
then use [simultaneous transfer](joint-repair.md#choosing-the-names)
on $I$. We spell out why its choices and payments work.
Each exception $E_x$ is distinct, since it contains a unit
of $Y$ and exchanging it for $x$ preserves the entire palette
and would lose another class with the same exception. Thus
at most one unit of loss per such site needs attention.
The other demands are met at $1+e(S\cap Y)$ at sites $S$
before the transfer. In particular the selecting sites
$Q_i+i$ and $Q_i-u+i+j$ have respectively at least two and
three names, since they have at most two points in $Y$.
The prescribed choices therefore work, even when the traces
repeat. All transfers and the payments for drops away from
the $E_x$ apply unchanged. The only new possible losses there
are at $Q_i+t$, $t\in T$.

Consider $E=E_x$. It is in none of the $F_i$. If $i\in E$
then $Q_i$ misses $B_x$, so $F_i$ misses $B_x-i$ and
hence $F_i\notin L_{B_x}$. If $i\notin E$ the site has
too many points in $Y$ to contain $Q_i$.

There is at least one unit in $I\cap E$. Each part of the
[directed transfer](joint-repair.md#transferring-the-exceptions)
can cost at most one drop at $E$. A drop requires that $E$
avoid the part's trace $Q$ and meet the one or two starting
vertices used to choose its name. **If just one starting
vertex $i$ is present, a drop is impossible.** Indeed
$Q=Q_i$ misses $B_x$. The selecting site misses $B_x-i$,
since any other starting vertex lies in $Y$ outside $E$
and so outside $B_x$. The selected name cannot be in
$L_{B_x}$. Thus every drop uses a part with at least two
units in $E$. At least one unit remains to pay the earlier
loss.

We have a saving with just the three marks $T$, and possible
shortfalls in their single-mark columns at at most three
ordinary four-sets. This contradicts the first variation.

## Five or six centers among eleven units

On eleven unit marks take $k$ chosen Hilton–Milner centers
with equal blocks grouped together. Suppose distinct blocks
omit one another's chosen centers. The following group sizes
are impossible at $n\ge16$ if at least **four other units**
have classes with four-sets as above.
$$
 \begin{array}{c|c}
 k&\text{group sizes}\\\hline
 5&1+1+1+1+1,\quad 1+1+1+2\\
 6&1+2+3,\quad 2+2+2
 \end{array}
$$
Call the units with the additional classes available.
In the first row $|Y|=6$. The singleton groups use distinct
five-subsets of $Y$, since the exceptions are distinct.
Every member of $Y$ belongs to at least two such blocks.
The shared point test forces $Q_i$ off those blocks, hence
off $Y$. It also forces it off the block of size two in
centers whenever $i$ belongs to that block, since the
four points of $Y$ there meet each of the five-subsets
in at least three. Take any three available points. Every
block meets them, giving the contradiction above.

In the second row $|Y|=5$. For $1+2+3$ the singleton block
contains $Y$, and the other two use four and three of $Y$.
Choose one available point common to all three blocks, possible
since their intersection has size at least two. Choose one
further available point of the four. The shared point test
with the singleton block gives all the hypotheses.

For $2+2+2$ let the omitted points of $Y$ in the three blocks
be $v_1,v_2,v_3$. If these are distinct take one available
point in all three and one more available point. Each belongs
to two blocks with distinct omissions and so its trace avoids
$Y$ and all blocks containing it. If exactly two are equal,
take two available points common to all three. This again
suffices.

Finally suppose all three omit the same $v$. At least three
available points occur in all three blocks. Their traces miss
the union, which includes every mark except $v$. Two either
both miss $v$ or both contain it. In the first case take these
two as $I$ above. In the second erase their classes and units
directly together with the six Hilton–Milner classes and units.
Every earlier exceptional loss is paid, since the two centers
belong to every block and their classes are outside its palette.
The only possible losses are on extensions of the two traces,
each containing $v$ and three ordinary points. Apply the
second variation. This completes the proof.
