# Pricing all cheap deletions at once

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Suppose $b=n-9+W$ intersecting families of five-sets cover demand
$1+e(S)$ at $n\ge12$ points, where $e$ has total weight $W$ and
at most ten positive points. For each of any chosen collection
of colors designate one point as center. Suppose the weights of
the **distinct** designated centers sum to at most $K$. The
choice may depend on the families.

Classify the designated colors into six types. Their members
missing the center are called exceptions.

| Count | Allowed exceptions |
|---|---|
| $h$ | At most one |
| $c$ | At most two |
| $d$ | At most three |
| $q$ | All contain one fixed four-set |
| $t$ | All contain one fixed triple |
| $p$ | All contain one fixed pair |

The fixed set is chosen separately per class and may repeat.
One can use any applicable type for a color. The following
restrictions on the counts hold simultaneously.

1. For $m=10,11$ the cheapest $n-m+K$ colors have total cost
   at least $126,85$ respectively. Use the prices
   $1,2,3,m-4,\binom{m-3}2,\binom{m-2}3$ in table order.
   Skip the test if there are too few colors.
2. For $m=12$ take **any** $n-12+K$ colors. Count the pairs,
   triples and four-sets selected. If the corresponding entry
   in the [mixed matching table](mixed-lists.md#theorem) exists,
   the total cost of the remaining colors at prices $1,2,3$
   must **exceed** that entry.

In particular a subcollection of one-exception classes with
center weights summing to at most $J$ has at most $n-13+J$
members whenever $n-12+J\le41$.

## Proof

Fix one selection for a test. At every center pay for as many
of the selected classes as possible up to its weight. If $a$
classes are paid, $a\le K$. Among the remaining selected classes
choose exactly $n-m$ and delete their centers. These points now
have weight zero since all available units there were spent.
Pad with other points of residual weight zero to delete $n-m$
points in all, possible since $m$ is at least the number of
positive weights. Unused selected classes stay in the cover.

Erase the $a$ paid colors and the $n-m$ chosen colors. This
leaves $m-9+W-a$ classes and weight $W-a$. The residual demands
cover the loss of paid names through their centers by the decrease
in weight there. The only possible losses are the exceptions of
the erased colors. We can overcount by using **all** selected
colors and charging their full allowances. A fixed trace meeting
deleted points leaves no exceptions and can be replaced by any
trace of its size for this upper bound.

On ten points each complementary pair costs a loss. Its demands
total $2+W-a$ and only $1+W-a$ names are left. On eleven use the
[85-loss theorem](losses-eleven.md#theorem). On twelve the
[mixed table](mixed-lists.md#theorem) would give a matching with
at most nine retained losses, contradicting
[ten losses on every matching](ten-losses.md#theorem). For the
one-exception bound use the first entry, 41, at $m=12$ with
$K=J$. This is the [paid deletion argument](no-triple.md#a-deletion-at-any-order)
applied to every subcollection.

## The maximum discount

Give the six types arbitrary nonnegative discounts. The maximum
of their dot product with feasible counts is an upper bound on
the total discount. Use an additional bound $h\le h_{\max}$
if known. This allows several independent systems of discounts
on overlapping collections by subtracting each maximum separately
from the requirement.

[The integer code](deletion_prices.py) fixes $h,c,d,q$ first.
In the matching test choose $i$ pairs, $j$ triples, $k$ four-sets
and put $r=n-12+K-i-j-k$. For $0\le r\le h+c+d$ the least
individual cost is
$$
                  r+(r-h)_++(r-h-c)_+.
$$
If it fits the table allowance, $t<j$ is necessary whenever
$p\ge i$ and $q\ge k$. The table uses just $i=0,1$, so this
gives two caps on $t$, according as $p=0$ or $p>0$.

For each $t$ maximize $p$. The budget gives one cap. For the
ten- and eleven-point tests take the cheapest available classes
in order before using pairs. If $s$ further classes are needed
and even $s$ pairs in the remaining slots give too small a
cost, impose $p<s$. A negative cap excludes the prefix. Failures
persist as more classes are added, justifying the early stops.

To price many rows on the same counts, fix four coordinates
and the sum of the other two. Keep only the two endpoints of
each such line. This preserves the maximum of **every** linear
function. Repeat over the fifteen choices of coordinates. No
interpolation of feasible colorings is needed.
