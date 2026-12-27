# Compressing three unmarked points while preserving the price

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A reduction in rank

Let $m\ge3$. Give $2m$ points nonnegative integral weights $e_i$
of sum $W$. Call the $t$ points of positive weight marked. Suppose
$W+2d+1$ intersecting families cover every $(m-1)$-set $S$ at least
$d+e(S)$ times, where $d\ge1$ and $e(S)$ is its total weight.

One can reduce to the same assertion on $2m-2$ points at rank $m-2$,
with the same weights on the marked points, the same $d$ and the same
number of families, in each of the following cases.

* $t<m$.
* $t=m$ and $d\le2$.
* $t=m$ and the least positive weight $w$ satisfies
  $\binom{w+1}{\lfloor(w+1)/2\rfloor}<m-1$.

The operation replaces an unmarked triple by one unmarked dummy.
In particular, for any fixed number $t\ge2$ of marked points,
a saving of this kind at any $m>t$ implies a saving already at $m=t$.
The proof also gives restrictions on when a specified triple can fail
with more marks.

## Middle palettes

Use [complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path)
$P(X)$ for all subsets. If an $m$-set $X$ and its complement each
contain an unmarked point, then
$$
                   d+e(X)\le |P(X)|\le d+e(X)+1.               \tag{1}
$$
For the lower bound drop an unmarked point and use the demand.
Apply the same argument at the complement for the upper bound.
In a clique of such middle sets differing only by swaps of unmarked
points, all palettes of the lower size agree and all of the upper
size agree. Indeed two adjacent sets contain a common $(m-1)$-set
of the same weight. For the upper size apply this at the complements.
The smaller palette is contained in the larger when both occur.

Fix a triple $U$ of unmarked points, with remaining ground $M$.
A middle set in the reduced problem has size $m-1$ on $M+\ast$.
If it omits $\ast$, adjoin one point of $U$ in the original ground.
If it contains $\ast$, replace $\ast$ by two points of $U$.
Use the **majority palette** among the three resulting middle sets.
This exists by (1) and the clique observation. Complementary reduced
middle sets have complementary majority palettes.

For every reduced site $S\subset M$ of size $m-2$, choose a list
$L_S$ of size $d+e(S)$ contained in every majority palette extending
$S$. To see this is possible, let $C$ be the majority palette of
$S+\ast$. Each of the three lists $P(S+v)$, $v\in U$, lies in $C$
because $v$ belongs to at least one of the two or more pairs
witnessing $C$. Every majority palette for an extension
$S+i$ with $i\in M\setminus S$ contains at least two of these lists.
Thus any two such palettes contain a common list of size at least
$d+e(S)$ inside $C$. Since $|C|\le d+e(S)+1$, at most one name of
$C$ altogether can be absent from the extension palettes. This
proves the choice. Disjoint sites of this type have disjoint chosen
lists by extending them to complementary middle sets.

## The only obstruction at a site containing the dummy

Write the site as $A+\ast$, so $|A|=m-3$, and put $Z=M\setminus A$,
$|Z|=m$. Let $Q_v$ be any $D=d+e(A)$ names from
$P(A\cup(U\setminus\{v\}))$ for each $v\in U$.
We may choose any one of the $Q_v$ which avoids the $L_S$ for all
$(m-2)$-sets $S\subset Z$. Different sites containing the dummy
already intersect, so these choices are independent.

Suppose every $Q_v$ is blocked. For each $v$ take a blocking
$S=Z\setminus\{i,j\}$ and $x_v\in L_S\cap Q_v$.
The majority palettes of $A+i+\ast$ and $A+j+\ast$ both omit
$x_v$, by complementation and the choice of $L_S$. Each contains
at least two of the $Q_u$. Consequently $x_v$ belongs to $Q_v$
and to neither of the other two lists. The three names $x_v$ are
distinct. Also the three pairs of blocking indices are disjoint
since a majority palette cannot omit two of these names.

In particular $\left|\bigcup_v Q_v\right|\ge D+2$, by adding the
other two private names to any one list. All these names occur at
$A\cup U$. If $Z$ has an unmarked point, (1) bounds this last
palette by $D+1$. Thus any obstruction requires an **entirely
marked** $m$-set $Z$, with $m\ge6$. This proves the result for
$t<m$.

## A code forced at exactly $m$ markers

Now $t=m$. The only possible obstructing $Z$ is the set of all
marked points. Denote the set of all unmarked points by $C$.
Fix lists $Q_v$ of exactly $d$ names from $P(C-v)$ for $v\in C$.
These serve simultaneously for every choice of $U\subset C$ at
the potentially obstructing site $(C\setminus U)+\ast$.

For each $i\in Z$, the $m$ palettes
$$
                        P(C-v+i),\qquad v\in C,
$$
form a clique as above, so at most one name varies among them.
Let $H$ consist of those names varying at two or more distinct
indices $i$, so $|H|\le\lfloor m/2\rfloor$. If every triple $U$
is obstructed, the preceding proof shows that for all distinct
$v,w,z\in C$,
$$
                   (Q_v\cap H)\setminus(Q_w\cup Q_z)\ne\varnothing.
                                                                    \tag{2}
$$
Indeed the two blocking indices for $v$ both see the private name
in the palette at $v$ and omit it in their majority palette on the
triple. This yields a family of $m$ subsets of $H$ in which none
is covered by the union of two others.

If $d\le2$, each $Q_v\cap H$ needs a name in no other set. Otherwise
at most two other sets cover it, contrary to (2). This is impossible
by the size of $H$.

Finally put $B=\bigcup_v Q_v$. Each marked index $i$ has
$|B|\le d+e_i+1$, since its clique of palettes is nested and
contains the corresponding lists. Thus $D_v=B\setminus Q_v$
has size at most the least positive weight plus one. Fix $v$.
The $m-1$ sets $D_v\cap D_u$ for $u\ne v$ form an antichain
in $D_v$. In fact for distinct $u,z\ne v$ condition (2) supplies
a name in $Q_z$ absent from $Q_v\cup Q_u$, in $D_v\cap D_u$ but
outside $D_z$. Sperner's bound now gives
$m-1\le\binom{w+1}{\lfloor(w+1)/2\rfloor}$ for the least positive
weight $w$. This proves the final case.
