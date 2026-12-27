# Pair counts after restricting a five-family

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be a maximal intersecting family of five-sets with no
common point. Retain any $m\ge12$ points $U$. Let $t$ count
pairs **in $U$ meeting every original member of $F$**. The
restriction satisfies
$$
                      |F[U]|\le T_t(m)
$$
with exactly the [original capacity bounds](five.md#normalization-and-capacities).
All extensions inside $U$ of the $t$ pairs are retained members.
If a maximal nonstar completion on $U$ acquires even one new
transversal pair, the bound improves by at least **eleven**.
In particular the restriction need not itself be a nonstar.

Here is a direct application. Suppose the pair graph is a star
at an ordinary point with $t$ leaves, $k$ of them marked. On
$m$ ordinary points the class supplies at most
$$
                     T_t(m+k)-L_{m+k}(t)
$$
members containing no transversal pair of the class, where
$L_s(t)=\binom{s-1}4-\binom{s-1-t}4$. Retain the ordinary
points **and the marked leaves**. All $t$ pairs survive, so the
forced extensions on these $m+k$ points must be deducted before
counting any of the other ordinary members. The same calculation
works at $t=0$.

## A restriction bound in every rank

The [rank-four argument](retained-pairs.md#charging-each-new-pair)
has the following general form. Fix rank $k\ge2$, $m\ge2k$, and
upper bounds $C_q(m)$ for maximal intersecting nonstars on $m$
points with $q$ transversal pairs. With the analogous $F,U,t$
as above, let $B$ be any maximal nonstar completion of $F[U]$
and let $q$ count its transversal pairs. Then $q\ge t$ and
$$
        |F[U]|\le C_q(m)-\sum_{i=0}^{q-t-1}
                        \binom{m-k-1-i}{k-2}.                  \tag{1}
$$
Use zero for an impossible choice. One may maximize the right
side over $q\ge t$ if the completion is unknown.

Such a completion exists. The only issue is a restriction
contained in a star through $x$. Choose an original member
missing $x$, intersect it with $U$ and extend that trace to a
$k$-set $E$ inside $U-x$. Each retained member meets $E$.
Take $E$ and all $k$-sets through $x$ meeting $E$. These have
no common point and contain the restriction. Enlarge to maximality.

Every retained original transversal pair forces all its extensions
in $U$ by original maximality. Any member of $B$ avoiding the
pair would miss one such extension, so the pair remains a
transversal of $B$.

Order the other $q-t$ pairs. For a new pair $p$ choose an original
member missing $p$. It meets $U$ in at most $k-1$ points,
otherwise it belongs to $B$. Extend $p$ inside $U$ avoiding
those points, and for each earlier new pair also avoid one of its
points outside $p$. Every such extension belongs to $B$ and
misses the original witness, so is absent from $F[U]$.
These lists are disjoint. With $i$ predecessors at least
$m-2-(k-1)-i$ points are available besides $p$. This proves (1).

## The five-set comparison

At rank five $q\le5$ by the star and triangle classification.
For every $0\le t<q\le5$ form
$$
          T_t(m)-T_q(m)+\sum_{i=0}^{q-t-1}\binom{m-6-i}3 .
$$
These are polynomials of degree at most four for $m\ge12$.
All forward differences of orders zero through four at twelve
are nonnegative, with least value at order zero equal to eleven.
This proves the improvement in (1). The
[integer check](retained_five.py) also extends the numerical
comparisons in the [capacity proof](five.md#normalization-and-capacities)
to the whole range $m\ge12$. It checks the triangle, the two
common-point bounds, the empty through-center part at three
leaves, and the allowance for more than four exceptions at
four leaves. Run `python3 -B retained_five.py`.
