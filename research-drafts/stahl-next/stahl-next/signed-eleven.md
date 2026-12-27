# Pricing the exceptions after replacement by stars

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Proposition

At eleven points a first improvement below 27 uses **at most two
units of marks**. We exclude the remaining weight three in the
[one-exception bound](high-eleven.md#proposition).

The issue is that replacing four one-exception classes by stars can
raise the loss to 30. Three remaining colors on ten points really can
leave only 27 sets uncovered. We keep the surplus memberships of those
three colors, including on sets outside the ten points.

## A price certificate for any number of exceptions

Fix a palette of sets at any uniformity. Replace some colors by stars,
where each replaced color has at most one member away from its center.
Let $r(S)$ be demand minus the resulting coverage, **without clipping**.
Suppose a collection $L$ satisfies

* whenever $E\in L$ and $u\notin E$, some $S\in L$ contains $u$
  and is disjoint from $E$.

Then the original loss is at least $\sum_{S\in L}r(S)$. Indeed count
memberships only on $L$. An exceptional member $E$ there forces the
loss of at least one member of its star there by intersection.
This comparison holds separately for every replaced color, including
when centers or exceptional sets repeat. Thus original coverage on $L$
is at most coverage after the replacements. Clipping the original
deficits at zero and counting also outside $L$ can only raise their sum.

For a certificate start with all $r(S)\ge0$ and delete sets failing
the displayed condition until stable. A set failing now cannot lie in
any admissible subcollection of the current set. Thus this finds the
largest such $L$ within the nonnegative sites. This is a sufficient test.
One can also allow several exceptions in a color if the exceptional
members in $L$ can be matched to distinct disjoint sets through the
center in $L$. The one-exception test needs no matching algorithm.

## Six signed demands

There must be $h=3$ or 4 size-101 classes. Replace all $h$ by stars
and put $x_i$ equal to their multiplicity at $i$ minus the mark there.
Write $j=7-h$ for the remaining number of classes. As in
[the replacement argument](high-eleven.md#replacing-several-classes),
$$
 \sum_i x_i=4-j,\qquad
 \sum_{i=1}^8 x_i\ge2-j
$$
in increasing order, since $26+h<35$. The ninth entry must be zero.
A negative value violates the second inequality, and a positive one
puts at least three units among the last three. Thus the total negative
mass is at most $j-2$, and the positive mass at most two.

If a single point carries surplus two, omit it. On ten points
the other $j$ colors must serve $210+84(j-2)$ units up to $26+h$
losses. They supply at most $84j$ by Erdős–Ko–Rado, leaving at least
42 losses. This proves the completeness of the six rows below.

Let $F_1,\ldots,F_j$ be the remaining maximal classes and put
$$
 r(S)=1-x(S)-\sum_{a=1}^j{\bf1}_{S\in F_a}.
$$
This gives two simultaneous conditions.
$$
 \sum_S r(S)_+\le26+h,\qquad
 \sum_a|F_a|\ge664-101h.
$$
The second uses capacity **before** replacement. At $h=3$ the four
classes, each of size at most 92, sum to at least 361, so each has
size at least 85. At $h=4$ the three sum to at least 260, so each
has size at least 76. All are in the [eleven-point
catalog](eleven.md#all-large-nonstars).

## Search and replay

[signed_eleven.cpp](signed_eleven.cpp) uses the shared
[type reader](eleven_types.hpp). Let $U$ omit all positive entries
of $x$. At a partial list let $d$ be the remaining clipped demand,
starting from $(1-x(S))_+$, and let $k$ colors remain. Choose the
next color maximizing its gain on the part of the support of $d$
inside $U$. It must gain at least
$$
 \left\lceil\frac{\sum_{S\subset U} d(S)-(26+h)}{k}\right\rceil
$$
there and at least $\sum_S d(S)-(26+h)-92(k-1)$ on the whole support.
Each new family must respect the earlier maximal gains on their earlier
supports. The total allowance for shortfalls from size 92 is
$92j-664+101h$. Discard a type when it spends more than is left.

The source cells for placement are those of the type. The target
cells allow transpositions preserving $x$ and **every already chosen
family**. This preserves all previous gains, tests and subsequent
prices. Use the [same ordering of cells](eleven.md#placing-two-families)
as for a pair. Charge each completed member outside a required support
against the corresponding allowance. With at least two families
already placed and a size cutoff at least 86 the code instead scans
the precomputed labelings of these large types, using singleton
target cells. When just one color remains, the [one-color
test](marked-ten.md#one-and-two-units) can reject the state early.
The last actual class is still enumerated for the price test.

| $h$ | Nonzero $x$ | Nodes by depth before choosing each family | Complete lists priced |
|---|---|---|---|
| 3 | none | 1, 5, 706, 4 | 0 |
| 3 | $1,-1$ | 1, 18, 4642, 0 | 0 |
| 3 | $1,1,-1,-1$ | 1, 0, 0, 0 | 0 |
| 3 | $1,1,-2$ | 1, 0, 0, 0 | 0 |
| 4 | $1$ | 1, 41, 31 | 42 |
| 4 | $1,1,-1$ | 1, 9, 0 | 0 |

Every complete list has a certificate of at least 27 by the deletion
rule above. No further lifting test for possible centers or exceptional
sets is needed. Run `leancap-run bash replay11.sh` from this folder.
