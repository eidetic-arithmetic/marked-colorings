# Sharp loss in the mean palette on biased faces

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Separation on faces](Residual-Faces.md#two-bounds-for-product-means) · [Switching owners](Switching-Owners.md#construction)

## An obstruction for arbitrary laws near one corner

For every $k\ge2$ there is a palette with the following properties.

* It has $N=2ns+1$ labels on the $n$-sets of $2n$ points,
  with $s=k-1$ and $n=O(k^2)$. All labels are opposite at
  complements. Each exchange changes at most $2s+1$ labels.
* There is a $k$-face of a matching cube with a corner $x_0$
  such that for **every** law on its corners switching each
  coordinate $i$ away from $x_0$ with probability $p_i\le1/4$,
  $$
          N-\|\mathbb E f(X)\|_1=2(2s+1)\sum_{i=1}^k p_i.      \tag{1}
  $$
  Here $f$ denotes the sign vector of labels.

Thus for the mean of the palette itself, the most likely
value in each coordinate gives a sharp prediction bound on
this entire range, even allowing arbitrary dependence between
coordinates. In particular $4s\sum_i p_i+o(k)$ cannot bound
the loss uniformly in $s$ for product laws. Improving
[the residual potential bound](Residual-Faces.md#two-bounds-for-product-means)
at such points would require going beyond that estimate of
the loss and the separate sum norm bound on the paid part.

## Clipping a list of point signs

Take a set $C$ of $2R+1$ points with a fixed order. Write
$t$ for the number absent from the current vertex. On
$t\le R$ replace the list of point indicators on $C$ by
the list with zeros just at the first
$$
                        d(t)=(2t-R)_+
$$
absent points. On $t>R$ use the opposite list at the
complementary vertex. It is the original list on both sides
of the middle edge $R,R+1$, and is all ones when $t\le R/2$.

Every exchange touching $C$ changes at most two entries of
this list. With $t$ fixed, exchanging one absent and one
present point changes at most one member of the selected
subset. When the absent set gains one point and $t$ stays
on the lower side, $d$ either stays zero or increases by one
or two. In the latter case the new selected set contains
the old one. This proves the assertion by reversal and
complementation, including the middle edge by the original
list there.

## Programming the constant part of the list

Set
$$
       H=4\binom{k}{2}+k,\qquad R=2H,\qquad n=2R+1+k .
$$
In addition to $C$ use a disjoint set $I$ of $k$ points,
and leave all other points ordinary. Begin with $s$ copies
of each point indicator. Clip one copy on $C$ as above.
Use as the additional label the bit $\mathbf1_{\{t\le R\}}$.

For $t\le H$ apply the first $H-t$ stages of the following
list to the current palette. For $t\ge 2R+1-H$ use the
opposite of the resulting palette at the complementary
vertex. Between these ranges use the initial palette with
its clipped copy and additional bit.

1. For every unordered pair of points $a,b\in I$ use a
   separate copy of each point, possible since $s=k-1$.
   Change the two readings $x_a,x_b$ into
   $x_a\vee x_b,x_a\wedge x_b$. Use four stages per pair,
   replacing the two entries in turn by constants, then
   installing the two new readings in turn. Finish one pair
   before starting the next.
2. Install a further reading of each $x_a$ for $a\in I$ in
   a distinct entry of the clipped copy on $C$, one per
   stage. These are called the tags.

Each stage changes at most one entry at fixed input.
All labels are opposite at complements by construction.

Outside the two ranges, where there are no stages, an
exchange touching one point of $C$ can cost one extra in
the clipped list. At a change of the additional bit the
clipped list is the original one at both ends, so the
two extra costs never add. An exchange within $C$ costs
at most $2s$. These estimates also apply on crossing into
either range, since the boundary stage count is zero.

Within the lower range, analyze first the cost at a fixed
stage count. A change of a single point bit in $I$ changes
at most $s$ entries from the first step, since the output
pair of each completed comparison changes in just one bit,
and partial comparisons only omit readings. Tags can add at
most one per point. On an exchange within $I$, when tags
have begun, the comparison of the two moving points is
complete and neither of its outputs changes. This saves two
and absorbs both possible tag costs. Thus exchanges within
$I$ cost at most $2s$ throughout. With one point of $I$ and
an ordinary point the cost is at most $2s+1$. When one
moving point belongs to $C$ and the other lies outside $C$,
the fixed-stage cost is at most $(s-1)+(s+1)=2s$, because
the clipped copy has no dependence on the moving point of
$C$. The stage count changes by at most one and this case
is the only one where it can change. Exchanges entirely
within $C$ or entirely among ordinary points also obey the
bound. Complementation proves the upper range.

## Evaluation on the face

Match each point of $I$ with a distinct ordinary point.
Match all of $C$ bijectively with the remaining ordinary
points. On the face fix the latter pairs to select $C$,
and at $x_0$ select the ordinary partner of each point
of $I$. Thus $t=0$ everywhere on the face and all stages
have been performed.

Starting at $x_0$, the number of changed entries in a
completed comparison is the sum of its two input bits.
The comparisons therefore account for $s$ changes per
switched pair. Each such pair contributes one more from
its tag and $s$ from the ordinary partner. Each entry
differs from its value at $x_0$ with probability at most
$1/2$, since even a disjunction changes with probability
at most $p_i+p_j$. Hence every initial entry is a median.
Twice the expected Hamming distance to that initial list
is exactly the left side of (1), proving the equality.
