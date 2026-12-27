# The order of the ordinary palette bound is sharp

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A coloring with no cores and full support

For sufficiently large $k$ put
$$
           m=\left\lfloor\frac{k^2}{1000\log k}\right\rfloor,
           \qquad p=m-2k+2 .
$$
There is a proper coloring of the ordinary $k$-sets with the
following properties.

* Every deletion of $k-3$ points leaves at most $p+1$ names.
* There are exactly $m$ names. Every name occurs both through
  and off every point.

This shows the order of magnitude in
[the ordinary palette argument](Three-Columns-Density.md#from-simultaneous-deletion-to-the-price)
is sharp. It also exhibits the exceptional equality on **all**
singletons. On a signed singleton there are $m-1$ free points
and both anchored lists are the full $m$ names. In particular
neither core covers nor loss of a name by requiring an individual
point can be assumed just from the ordinary local bound.

The marked price is a different question. We arrange that the
example violates a direct consequence of the marked palettes.

## Choosing the sites

Use a residual set $R$ of $2k-1$ points in a cyclic order, and a
set $P$ of $m-2k+1$ centers. The names are the centers themselves,
two further names $D,B$, and $2k-3$ extra names.

Call the following randomly prescribed sites special. A special
site consists of $a=\lceil 0.8k\rceil$ points of $R$ and $k-a$
centers. For each center $x$ choose one such site $U_x$ missing
$x$. For each extra name choose $k^2$ such sites. Use independent
uniform choices in the indicated domains. Also choose independent
uniform $(k-1)$-subsets $T,T_1,\ldots,T_k$ of $R$. Put
$J=R\setminus T$. A window is any $k-1$ consecutive residual points.

The following choices exist simultaneously.

1. All special sites have distinct residual parts. Each collection
   of sites of an extra name has union $P\cup R$ and empty
   intersection. The sets $T,T_1,\ldots,T_k$ are distinct and
   differ from every window. The $T_i$ cover $R$ and have empty
   intersection. Every window meets $T$ and every $U_x$.
2. Among the residual parts of special sites, $J$, and the
   $T_i$, any two distinct entries intersect in at least $0.24k$
   points and their union has at least $1.2k$ points.
3. For every set $X\subseteq P$ with $|X|=l\ge0.1k$ and $l\le k$,
   some $x\in X$ has $U_x\cap X\ne\varnothing$.
4. For every such $X$, fewer than $l$ special sites avoid $X$.

For 1 and 2 use the union bound. An individual center belongs
to a prescribed site of an extra name with probability
$(k-a)/|P|$, so $k^2$ trials suffice simultaneously for all
the centers and names. The other coverage and omission conditions
follow by the same estimate. The intersection and union
counts for each independent pair satisfy the usual hypergeometric
tail bound. Their expectations are respectively at least
$(0.32-o(1))k$ and $(1.28-o(1))k$, so the failure probability
per pair is exponentially small in $k$. These entries are
independent across any pair since $T$ itself is omitted in 2.

For 3 and 4 a single prescribed site avoids $X$ with probability
at most
$$
      \exp\big(-(k-a)(l-1)/|P|\big)\le k^{-15}
$$
for large $k$, allowing for the exclusion of its own center.
Either failure requires $l$ independent avoidances. There are
at most $m^l$ choices for $X$ and at most $(3k^3)^l$ choices
of the sites, so summing proves both claims.

## The coloring

Give every special site its prescribed name. Also give $J$ the
first extra name. Use $D$ on all other residual sites and all
$x+T$ with $x\in P$. Give $B$ to every $x+T_i$.

On the remaining sites use a center $x$ in the site such that
the site meets $U_x$, if possible. Choose so that each center
name occurs with every other center. Indeed for a pair $x,y$
we can assign one site with center set $\{x,y\}$ to each of
them, using distinct $(k-2)$-sets meeting both $U_x,U_y$.
All remaining sites with no eligible center receive $B$.

Each center class is intersecting by the rule involving $U_x$,
and every extra class is intersecting by 2. The only residual
site avoiding $T$ is $J$, so $D$ also works. For $B$ the
sites $x+T_i$ meet each other. Every other site of $B$ has
fewer than $0.1k$ centers by 3, but at least one. Its residual
part $S$ has more than $0.9k$ points and is contained in
$R\setminus U_x$ for any of its centers $x$. Two such residual
parts using centers $x,y$ have union of size at most
$|R|-|R\cap U_x\cap U_y|<1.8k$ by 2, so they meet. Each
also meets every $T_i$. Indeed $T_i$ has at least $1.2k-a$
points outside $U_x$ by 2. These points meet $S$ since
$|R\setminus U_x|\le1.2k$.

All the classes have full support and empty core. For a center
$x$ the sites having just that center include $x+Z$ for all
$(k-1)$-subsets $Z$ of $R$ meeting $U_x$ other than $T$ and
the $T_i$. These allow every residual point to occur and
every residual point to be missed. The exception $U_x$
misses $x$, and we made sure every other center occurs.
For the remaining classes the assertions follow directly
from 1 and the assignments.

## Every deletion

Delete $k-3$ points including $l$ centers. There are at most
$p-1-l$ surviving names of undeleted centers. Allow one more
for $D$. The remaining names must be $B$, or witnessed by a
special site or by $J$. This includes the names of deleted
centers, which now need their exceptions.

If $l\ge0.1k$, condition 4 gives at most $l-1$ surviving
special sites, leaving room for both $J$ and $B$ within $p+1$
names. Otherwise the remaining residual ground has size
$k+2+l<1.14k$. At most one special site or $J$ can survive
by 2. None of them can survive with a site of $B$. Indeed
their residual parts have union at least $1.2k$ with each
$T_i$. With a residual part $S$ of the second kind for $B$
the union has size greater than $0.9k+0.24k$, since $S$
misses $U_x$ and the other residual part meets it in at
least $0.24k$ points. This proves the bound.

## Failure of the marked comparison

Suppose these ordinary labels were chosen from a saving on
$m+3$ points with the other three marked. Off each window
we see all the names $C=P\cup\{D\}$, of size $p$.
Indeed take the disjoint window starting $k-1$ steps later
and append any center to it. The name has to be that center
by 1 and the coloring rule. Appending the unused residual point
gives a residual site which is not $J$ by 1 and hence has name
$D$.

The walk by $k-1$ steps goes around an odd cycle of windows
with successive windows disjoint. By the
[actual column comparison](Three-Units-All-Ranks.md#comparing-columns),
each window determines the vector of one-mark palettes on both
its neighbors. In detail, for a $(k-2)$-subset $T'$ of that
window the vector on either neighbor has entries
$K_i(T')\setminus C$. Thus the vectors agree two steps apart,
so all agree. But neighboring windows with identical vectors
require $W+3$ names outside $C$, where only $W+2$ are available.
This excludes the marked realization.
