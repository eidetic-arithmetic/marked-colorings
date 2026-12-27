# Dense labels without a common center, and why the cycle matters

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Sharp dependence in the ordinary step

The ordinary inputs in the
[simultaneous center theorem](Three-Columns-All-Traces.md#a-restriction-of-a-first-failure)
allow the density off every point to be as large as
$\exp(-O(h/k))$ for **every** name. Here is a construction.
Take sufficiently large $k$, an integer $6\le l\le k/4$, and
$h=(k-1)l$. We give a proper coloring of the $k$-sets with
$p=h-2k+2$ names with these properties.

1. Every nonempty $v$-set sees at most $v-1$ names.
2. For each name and each point $x$ there are $3k$ points off
   $x$ on which the name has density at least $4^{-l}/(2h)$.
3. No cyclic order of any $2k-1$ ordinary points has the same
   $p$ names visible off every consecutive $(k-1)$-set.
   Nevertheless there are **three pairwise disjoint**
   $(k-1)$-sets off each of which all $p$ names are visible.

If we use all allowed memberships in the construction instead
of choosing one name, the density in 2 is at least $4^{-l}$.
In particular when $l$ grows at least as a positive constant
times $\log k$, even the single-name version has density
$\exp(-O(h/k))$ in 2. Taking $l$ a small positive multiple
of $\log k$ shows why an inverse-polynomial threshold cannot
require a center on all grounds of order $k\log k$ without
a large enough constant. This is an example for the ordinary
step only. The three disjoint sets in 3 already contradict
the mixed marked demands in a saving.

## Blocks and permissions

Partition into $k-1$ blocks of size $l$. In each block put
$l-3$ ordered points first and three terminal points last.
Give each first point $u$ a name and give the terminal triple
one joint name. For a block $B$ use the following permissions.

* The name of $u$ is allowed through $u$ with any later
  point of $B$, and also on every site containing $B-u$.
* The terminal name is allowed when at least two terminal
  points occur.

Each name is intersecting. For $u$, a site containing $B-u$
meets every permitted site through $u$ by the later point.
Every site has two points of some block, hence a permission.
Counting $l-2$ names per block gives $p$.

In fact even the full permissions obey 1. On a nonempty
trace of size $j$ in a block, the number of names visible
by the through-point rule and the terminal rule is at most
$j-1$. With no terminal point, the last point cannot have a
later partner. With terminal points at least one unit is
lost in their joint rule. The only possible new name from
the $B-u$ rule needs $j=l-1$ or $l$, and then the $l-2$
names of the block already give the bound. Add over blocks.

For 2, to see $u$ off $x=u$ use $B-u$. For $x\ne u$ use
$u$ and one of the later points different from $x$. For
a terminal name use two terminal points off $x$. Include
these required points in a $3k$-set off $x$. A random
$k$-subset includes them with probability at least $4^{-l}$
by $l\le k/4$. Thus all the density assertions for full
memberships hold.

## Three disjoint transversals

Let $X_i$ consist of the $i$-th terminal point of every block,
for $1\le i\le3$. Off each $X_i$ every name has at least
$\binom{h-k-1}{k-2}$ permitted witnesses, by specifying two
points of its block off $X_i$.

We can retain these three simultaneous visibility assertions
and 2 with a single name per site for all sufficiently large
$k$. Choose independently and uniformly among the permissions
at each site. The chance of missing any prescribed name off
any one of the $X_i$ is at most
$\exp(-\binom{h-k-1}{k-2}/h)$. For each name and point use
the $3k$-set specified above. On it the expected number
of sites assigned that name is at least
$4^{-l}\binom{3k}k/h$. This grows exponentially since
$l\le k/4$ and $h\le k^2$. The independent lower tail
bound for half the expectation and a union bound suffice.

Conversely a $(k-1)$-set off which all names occur has
at most one point in each block. Two terminal points would
kill the terminal name, while a first point and another point
kill the first point's name, including its $B-u$ permission.
So each such set is a transversal. If every consecutive
window on a $(2k-1)$-cycle were a transversal, each block
would occur exactly once in each of $2k-1$ windows. Each
point occurs $k-1$ times, whereas $k-1$ does not divide
$2k-1$. This proves 3.

Finally at a saving, whenever all $p$ names occur off every
vertex of an odd cycle of disjointness on $(k-1)$-sets, the
[two-neighbor comparison](Three-Columns-Density-Example.md#failure-of-the-marked-comparison)
applies. For a fixed vertex take a $(k-2)$-subset of it.
The complement of the corresponding two-mark palette minus
the common $p$ names determines the one-mark palette on
either neighbor. Thus the three-column vectors agree two
steps apart and hence are all equal. Adjacent vectors cannot
agree, since that would require $W+3$ names outside the $p$
names. This applies to the triangle $X_1,X_2,X_3$.
