# Linear and quadratic readings on touching three-faces

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Astra found the
even-dimensional orientation and the extra rank obtained by
crossing within each group. We use them on a band of masks,
with the existing computer-assisted width-two theorem as the
last step.

[Critical triples](Critical-Triples.md#a-merge-tests-precisely-the-triples-through-its-pair)
· [Twenty-eight points](Fourteen-Signs.md#the-theorem)
· [The common core theorem](Junta-Descent.md#the-exterior-consists-of-exact-stars)

## A width-two theorem for ten coordinates per name

On $2k+2$ points take nonnegative integral marks of sum $W$,
and any positive integral base $u$. Suppose the marks are
on a set $K$ of size **at most $k+13$**. Each name must satisfy
at least one of the following conditions.

* The traces on $K$ of its occurrences are nonempty and
  pairwise intersecting.
* The name is determined by at most **ten** points of $K$,
  possibly different for each name.

**Theorem.** Lists of size at least $u+e(S)$ on all $k$-sets,
disjoint on disjoint sites, require at least $W+2u+2$ names.

The first condition permits arbitrary dependence off the core.
It suffices that the name be supported inside a family with
the stated traces. We keep actual names throughout. The second
condition is also allowed for a name that takes disjoint
traces. In particular there cannot be a width-two saving
consisting only of names of order at most ten when
$n=2k+2\ge3\cdot2^{320}$, with **no** restriction on the marks.
For this last consequence take $u=1$ and apply the common core
theorem at $h=2,q=0,D=10$. Its square-root bound gives a core
of size at most $k-10$. Remove the exact stars outside the core
with their marks. Complete any remaining trace while avoiding
the at most ten exterior points inspected by the name in
question. This shows that the dependence of that name reduces
to the same ten points intersected with the core.

## Merging inside a band

We may assume $k\ge14$, by the known lower bound through rank
thirteen (rank one is immediate). If $u>k$, averaging the
demands and using Erdős–Ko–Rado already requires at least
$W+(2k+2)u/k>W+2u+2$ names. Extend each name of
the first type to all lifts of its accepted traces. Suppose
the palette has size $W+2u+1$. Write $s=|K|$. Traces with
$\max(0,s-k-2)\le |X|\le k$ are feasible. Their lists $P_X$
meet $u+e(X)$, and
$$
 P_X\cap P_Y=\varnothing\quad\text{if}\quad
 X\cap Y=\varnothing,\quad |K-(X\cup Y)|\le2 .                   \tag{1}
$$
Indeed this is just the condition for disjoint completions.
If $s\le28$, pad to 28 with zero marks and use the lists on
the traces of thirteen-sets. These traces are feasible and (1)
applies to every disjoint pair, contradicting the known bound.

For $s\ge29$ keep the band
$$
                    13\le |X|\le s-13.
$$
It is present by the size hypothesis. Merge two points by
summing their marks and always taking both or neither in the
old mask. Every new mask in the band lifts to an old one in the
band. Nothing changes in the demands, and each name still has
one of the two properties.

Failure can only come from an old pair of disjoint masks
carrying a common name and leaving exactly three unused points
including the merged pair. Such a name must be of the second
type. Reaching $s=28$ suffices. We prove that some merge always
works as long as $s\ge29$.

For any name of the second type, pad its determining set to
ten coordinates. Its predicate on these coordinates satisfies
the single-name condition (1) on the **whole** ten-cube.
Indeed two disjoint masks there with $g\le2$ holes can be
padded using all the other points to sizes $13,s-g-13$.
Thus if the name blocks a merge, all three holes lie in the
determining set. The projected predicate accepts two disjoint
masks with exactly those three holes.

## A rank bound for one predicate

Use an arbitrary even dimension $D\ge4$ here. In the application
$D=10$. Take **all** three-faces $[A,A+T]$ in which the
predicate accepts $A$ and the complement of $A+T$. Call
them critical faces. Their six interior masks (all vertices
except the two displayed corners) all miss the name at both
a mask and its complement, by (1).

Pair each face with the opposite face and take the one with
smaller base. This is unique since $D-3$ is odd. The selected
interior masks have size at most $D/2$, and never include two
opposites. In fact any selected interior mask $H$ of size
$D/2$ has an immediate upper neighbor $H+i$ with accepted
complement. If the opposite were also selected, two accepted
complements of such neighbors would be disjoint leaving just
two points.

Join selected faces when their interiors share a mask. In each
connected component $G$ let $I_G$ be the union of the interiors.
Let $r_G$ count the distinct varying coordinates in the group
and $b_G$ count the distinct pairs varying together in a face.
Then
$$
                      |I_G|\ge b_G+r_G .                           \tag{2}
$$

Use the constant, the $r_G$ linear and the $b_G$ pair monomials
in membership signs. Suppose a combination $F$ vanishes on $I_G$.
On each face only the base and top can have nonzero values.
They give the same value $v$ because the cubic coefficient is
zero. Thus the three varying pair coefficients equal $v/4$,
and all three restricted linear coefficients vanish.

Suppose two faces share an interior mask $Z$. It cannot be
one step from the base on one face and one step from the top
on the other, by (1). Thus their bases have equal size.
The interval from the first base to the second top is itself
a critical three-face with $Z$ interior. It was selected by
the smaller-base rule and belongs to this group. Equality
of its corner values shows that **both original faces have
the same $v$**, even if they vary on disjoint triples.

Hence $v$ determines every pair coefficient in the group.
For each participating coordinate, restrict to a face varying
on it. The original linear coefficient plus the contributions
from fixed outside coordinates is zero, so that coefficient is
determined too. One vanishing value determines the constant.
This proves nullity at most one and gives (2).

In odd dimension, counting interior masks modulo complements
and joining faces by shared complementary pairs still gives
a bound of $b_G$ per group. Use the constant and pair monomials
alone. To cross two faces, orient them at the shared vertex.
All readings of these even monomials are unchanged when the
orientation is reversed.

## Counting events outside the band

For each second-type name, on a uniform random mask of all $s$
points take the event that its ten inspected coordinates fall
in a critical interior, in either orientation. Its probability
is $\sum_G |I_G|/512$. We claim these events are disjoint.

On the band this is forced because the opposite lists are
disjoint with combined demand $W+2u$, leaving at most one
name. To show it on the whole cube, suppose two particular
interiors of different names can occur together. Let $t$ be
the overlap size of the two determining sets. On their union
of size $20-t$, we can realize the two interiors simultaneously
with at least $4-t$ of each sign.

Indeed if one sign occurs fewer times, then one triple has just
one of that sign. Two in each would already give $4-t$. For
$t\le1$, flip one of the two majority bits of this triple
outside the overlap. For $t=2$ a shortage means the only
occurrence is shared by both triples, so a majority bit is
again available outside the overlap. For $t\ge3$ no shortage
is possible. Repeat if needed. The three free bits in each
face stay split. Each sign count on the union is now at most
16, so fill outside the union to put both counts between 13
and $s-13$, using $s\ge29$. This contradicts the disjointness
on the band.

Thus (2) gives
$$
                      \sum_G (b_G+r_G)\le512,                     \tag{3}
$$
over all groups of all names. If no merge were possible, fix
any 29 points. Every pair would belong to a critical triple,
so $\sum b_G\ge406$. Each of the 29 points belongs to at least
four groups, since a group covers at most nine partners of
a point and $3\cdot9<28$. So $\sum r_G\ge116$. This contradicts
(3) and completes the proof.
