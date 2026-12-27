# A common center across ordinary and marked sites

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A restriction of a first failure

Fix $k\ge2$, $1\le d\le k$ and any number $z$ of designated
points with nonnegative integer weights of sum $W$. Add $m$
ordinary points of weight zero. Assume $m+z\ge2k$ is the first
order, with these designated points and weights fixed, admitting
a saving to
$$
                       m+z-2k+2d-1+W
$$
names for demand $d+e(S)$ on the $k$-sets. Use all the actual
memberships of each name. We may even enlarge each class to
a maximal intersecting family.

For any set $Q$ of $h$ ordinary points consider **all types**
of sites on $Q$ and the designated points. At type $J$, a subset
of the designated points of size at most $k$, take the ordinary
traces of size $k-|J|$ of sites whose designated part is $J$.
Given $0<\delta\le1$, call a $3k$-set of ordinary points dense
for a name at this type if at least a fraction $\delta$ of
its $(k-|J|)$-subsets are traces of the name.
Write $L=\log(2e/\delta)$. For three designated points and
$d=1$ the saving budget is $m-2k+4+W$. The same estimate
will work for arbitrary $z,d$, with no dependence on $W$.

There are absolute constants $K,\eta>0$ with the following
properties.

1. Suppose $h\ge Kk L$ and $\delta\le1/(2h)$. Except for
   $O(\sqrt{khL})$ points of $Q$, each $x\in Q$ has a
   different name $c_x$ dense somewhere on the ordinary sites
   of $Q$, yet of density less than $\delta$ on **every**
   $3k$-set in $Q-x$ at **every** type.
2. For any $Ck\log(2k)\le H\le m$, with $C$ a sufficiently large
   absolute constant, we can reduce to $H$ ordinary points and
   the same marks, with $H+z-2k+2d-1+W$ names, at a local cost of
   at most
   $$
                  O\big(k e^{-\eta H/k}\big).
                                                               \tag{1}
   $$
   At each type in every remaining $3k$-set this bounds the
   **average number of missing incidences per site**, with multiplicity. In
   particular one can require cost at most $k^{-A}$ by
   stopping at $H=\lceil C_A k\log(2k)\rceil$ for any
   prescribed $A>0$ if $m$ is at least that large.

Thus the second assertion is an approximate restriction.
Maintaining exact demand during this restriction would be
stronger.

## Counting ordinary names on every restriction

There are at most $v-1$ ordinary names on any $v$ ordinary
points with $1\le v\le m-2k$. Otherwise remove those $v$
points, losing at least $v$ names because their sites are
disjoint from all retained sites. This gives a saving at a
smaller order at least $2k$ with unchanged marks. In particular,
in the range $h\ge KkL$, any $3k$ ordinary points see at most
$h$ names.

We claim there are at most $2h$ names dense on ordinary
sites somewhere in $Q$. Delete points in $Q$ independently
with probability $4k/h$, conditioning on at least $2k$
deletions. This event has probability at least $1/6$ by
Cauchy–Schwarz and the bound $16k^2+4k$ on the second moment
of the deletion count. Each dense ordinary name survives
with conditional probability at least $1/2$, by the
[first random deletion estimate](Three-Columns-Density.md#a-random-deletion-estimate)
on one dense set, taking $K$ large. At most $h$ names are
seen on the remaining ordinary points by the first paragraph,
proving the claim.

## A small sample detects a common center

Consider the names dense on ordinary sites of $Q$ somewhere.
For each such name $c$ take the intersection $I_c$ of **all**
the $3k$-sets of $Q$ dense for $c$ at any type.

Suppose $U\subseteq Q$ misses $I_c$. Sample $Y\subseteq U$ by
independent choices with probability $q$ and $qL$ sufficiently
small. Then
$$
       \Pr(\text{some ordinary site in }Y\text{ uses }c)
                                     \le K_1 q^2 L .          \tag{2}
$$
We use the following fact about any intersecting increasing
family $\mathcal G$ under independent sampling at rate $q$.
For $q$ sufficiently small, if its probability $\mu$ is at
least $q^2$, then some point occurs with conditional
probability at least $1/8$ given $\mathcal G$.

To prove the fact, generate a pair of disjoint random sets
with these marginals independently over the coordinates.
Use the orthonormal product expansion of $g=\mathbf 1_{\mathcal G}$
with single-coordinate signs replaced by $(Y_i-q)/\sqrt{q(1-q)}$,
where $Y_i$ indicates membership. The two copies of each
coordinate have correlation $-\lambda=-q/(1-q)$, so
$$
             0=\sum_S(-\lambda)^{|S|}\widehat g(S)^2 .
$$
Put $b_i=\Pr(i\in Y\mid\mathcal G)-q\ge0$. The level-one
coefficients are $\mu b_i/\sqrt{q(1-q)}$. Dropping the
positive even levels and bounding the higher odd terms by
$\lambda^3\mu$ using Parseval gives
$$
               \sum_i b_i^2\ge (1-q)^2(1-\lambda^3/\mu)
                                \ge 1-O(q).
$$
Meanwhile subadditivity of entropy under conditioning gives
$$
    \sum_i D(q+b_i\Vert q)\le\log(1/\mu)\le2\log(1/q),
$$
where $D$ denotes binary relative entropy in natural logarithms.
Indeed the full relative entropy from the product measure is
$\log(1/\mu)$ and dominates the sum of its marginal versions.
For $0\le b\le\sqrt q$ the second derivative bound gives
$D(q+b\Vert q)\ge b^2/(2(q+\sqrt q))$. For $b>\sqrt q$ use
$$
 D(q+b\Vert q)\ge b\log(b/q)-b
                  \ge b(\tfrac12\log(1/q)-1).
$$
If all $b_i\le1/8$, the smaller ones therefore contribute
$o(1)$ in squares and the larger at most $1/2+o(1)$.
This proves the fact.

Now take $\mathcal G$ to be the event in (2), increasing
and intersecting by ordinary properness. If $\mu\ge q^2$
take a point $x\in U$ from the fact. Since $U$ misses $I_c$,
there is a dense set avoiding $x$ at some type, possibly a
marked one. An ordinary site in $Y$ using $c$ must meet
every trace of that type for $c$. Thus $Y$ hits all those
traces in the dense set, an event of probability $O(qL)$
independent of sampling $x$, by the
[first random deletion estimate](Three-Columns-Density.md#a-random-deletion-estimate).
The estimate applies unchanged to traces of size $k-|J|$
among $3k$ points. Its only use of the rank is that a
uniform half retains enough points with probability at
least $1/2$. Hence $\mu/8\le q\cdot O(qL)$ as needed.

## A matching for the distinct names

For any $U\subseteq Q$ let $B(U)$ consist of the names with
$I_c\cap U\ne\varnothing$. When sampling $Y\subseteq U$ as
above, we need at least $|Y|-6k+2$ names dense on ordinary
sites inside $Y$. This follows from coloring each $3k$-set
in $Y$ by a name dense there, possible by the ordinary bound
$h$ and $\delta\le1/(2h)$. The coloring is proper and the
ordinary Kneser theorem applies when $|Y|\ge6k$. The same
lower bound holds when $|Y|=6k-1$, and is nonpositive for
smaller sets. By (2) the contribution from names outside
$B(U)$ has expectation at most $2hK_1 q^2 L$.

Each name in $B(U)$ contributes with probability at most $q$.
Indeed to be dense on an ordinary $3k$-set in $Y$, its entire
$I_c$ must be present, in particular a fixed point of
$I_c\cap U$. Hence
$$
           q|U|-6k \le q|B(U)| + 2h K_1 q^2 L .
$$
Taking $q=\sqrt{k/(hL)}$ shows that the Hall deficiency in the
graph $x\in I_c$ is $O(\sqrt{khL})$. This proves the first
assertion. In fact when $I_c\ne\varnothing$ the same argument
bounds its contribution by $q^{|I_c|}$, so the asserted matching
can use just names with **singleton** $I_c$, charging the others
to the quadratic term.

## Restricting the actual palettes

For each current $Q$ with $h>H$ take
$\delta_h=\exp(-\eta h/k)$, where $\eta$ is sufficiently
small. For large enough $C$, uniformly for $h\ge Ck\log(2k)$,
we have $\delta_h\le 1/(2h)$ and the first assertion applies
with fewer than $h$ exceptions. Select one pair $x,c_x$ and
remove the point and the name. Iterate to size $H$. At each
step apply the argument to the **original** families on the
current restriction. Indeed all previously removed names have
density less than their own earlier thresholds on every
$3k$-set still present. These thresholds are no larger than
$\delta_h$, so such names will never be selected again.

The deletion of names therefore leaves precisely the stated
budget, padding initially if needed. Fix any $3k$ remaining
points and any type. At each stage, of all original incidences
on those sites, an average of at most $\delta_h$ per site can
be lost to the removal of that name. The total average deficit
is at most
$$
       \sum_{h>H} e^{-\eta h/k}
          \le \int_H^\infty e^{-\eta u/k}\,du
          =O\big(k e^{-\eta H/k}\big).
$$
This proves (1).
