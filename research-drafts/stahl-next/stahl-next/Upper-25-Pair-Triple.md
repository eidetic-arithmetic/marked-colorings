# Moving the last alternating count away from a pair and a triple

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [single-mark setting](Upper-25-Alternating.md#theorem)
on $n\ge13$ points. Include an ordinary pair $P$ among the
pairwise disjoint blocks. The remaining ordinary blocks have
size four or more and the marked traces have size three or more,
**with one further block allowed to be one point smaller**.
The price is still at least $n-7$.

## A pair beside a shorter marked trace

Order the blocks consecutively with $P$ first. A shorter marked
trace $H$ has size two. In the [seven-point proof](Upper-25-Alternating.md#relevant-faces-without-an-allowed-site)
the only possible change is that a blocked side $A$ of size
five may contain both $P$ and $H$. Then $h(A)\le3$, so a length
seven alternating subface needs three points of $A$ and four of
the other side. But the three must include a point of $P$, so
the alternating word would start on the side occurring three times.
This is impossible. Thus the same proof applies.

## A pair beside an ordinary triple

Let $R$ be the ordinary triple. Use the same order with $P$
first, and the [signed count](Upper-25-Alternating.md#only-the-last-alternating-length-matters)
with $N=n-1$ and $b=N-7$ names. For a face of size $j$ let
$u_j$ indicate alternation starting positive. Write $\delta$ for
the coboundary, summing over one-point deletions modulo two.
Change just the final count $u_7$ to
$$
                u'_7=u_7+\delta g ,
$$
where $g$ indicates alternating six-faces starting negative,
avoiding $P$, and using some point of $R$ with negative sign.
This preserves
$$
           \delta u'_7=\delta u_7=u_8+u_8\circ\tau .
$$
Thus in the parity calculation take $x_b$ with coefficients
$u'_7$, leaving all earlier chains unchanged. It suffices to
give images to all faces containing a subface counted at some
step or its reversal. Relevance so defined is again preserved by
enlargement.

### Excluding the simultaneous blocks

Consider a face with neither side containing an allowed site.
If relevant, it contains an alternating six-face. Hence each side
has $h\ge3$, and any fully contained block must be $P$ or $R$.
Suppose both are fully contained, possibly in the same side.
Then $h(A)+h(B)\le7$, so no subface of size eight or more
can be counted. We show $u'_7$ vanishes on every seven-subface
in either orientation.

A nonzero $u_7$ needs one point from each of $P,R$ and five
outside them. A contribution to $\delta g$ requires a six-subface
avoiding $P$ with one point of $R$ and five outside them. There
are at most five points outside the two blocks in the whole face.
Thus a seven-subface contributing to $\delta g$ either uses
two points of $R$, whose deletions cancel by consecutiveness,
or uses one from each block.

If the blocks are in the same side, that side has at most one
further point because removing one point per block leaves at
most four. Its three possible alternating letters therefore
require the point of $P$ first, impossible for length seven.
Avoiding $P$ leaves at most two letters there, impossible also
for $g$.

If the blocks are on opposite sides, a seven-subface using one
point from each block and five other points has four letters
on the side of $P$ and three on the side of $R$. Indeed there
are at most three other points with $P$ and two with $R$.
If $P$ is positive, $u_7$ is exactly $g$ after deleting its
first letter. If $P$ is negative, both indicators vanish, the
second because the point of $R$ is positive. This proves the
claimed cancellation.

### Remaining images

Consequently on any relevant face with neither side containing
an allowed site, at most one ordinary block is fully contained,
so again the possible sizes are $43,44,53,54$. In the first two
cases the four-set or at least one four-set contains no block
by the preceding six-letter bound and exclusion of simultaneous
blocks, except possibly a $43$ face with the pair in the four-set.
That exception cannot contain seven alternating letters, and the
six-letter alternative avoiding $P$ leaves only two letters on
that side. In the last two cases the five-set contains just
one block and no marked trace. Hence the
[construction of the images](Upper-25-Alternating.md#constructing-the-images)
applies without change. This proves the theorem.
