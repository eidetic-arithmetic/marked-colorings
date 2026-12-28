# Merging marked points in every width

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Astra and Sol
developed the higher-degree rank argument. The example with
arbitrarily many independent obstructions uses Sol's choice
of separated local changes, here with all demands met exactly.

[Width two](Crossing-Faces.md#a-rank-bound-for-one-predicate) ·
[The common core theorem](Junta-Descent.md#the-exterior-consists-of-exact-stars)
· [Both lifts on actual sites](Two-Lift-Obstruction.md#every-pair-and-every-preliminary-choice)

## A bound independent of the marking

Use a full cube of traces on $K$. The width is $h\ge2$, marks
are nonnegative integers of sum $W$, the palette has
$W+2u+h-1$ names, $u\ge1$. Each mask $X$ needs at least
$u+e(X)$ names. Disjoint masks leaving at most $h$ points
unused must have disjoint lists. This is exactly the trace
problem for $k$-sets on $2k+h$ points when $|K|\le k$, all
marks are on $K$ and all lists depend only on their traces.
One may first extend any name whose nonempty traces are
pairwise intersecting and which never occurs at the empty
trace to all lifts of the same traces.

Call a name bad if it accepts disjoint masks, allowing the
empty mask twice. Suppose every bad name depends on at most
$D$ points. One can always take $D\le|K|$. Put $l=h+1$.
If $D<l$ there is no system, since the empty mask must receive
a name and its accepted trace can then be used on both sides
leaving at most $D$ holes.

**Theorem.** By repeatedly merging pairs of points and adding
their marks, we can reach $s$ points with
$$
 \binom s2 \le
       \frac{(h-1)2^{D-1}\binom l2}
                 {2^h-1-[h\text{ odd}]} .                        \tag{1}
$$

Each surviving list is the unchanged old list on the union of
the corresponding blocks. No name is split, duplicated or
deleted. In particular $s=O(h^{3/2}2^{(D-h)/2})$.
With $D'=\min(D,s)$, one may use $D'$ in (1) and, when
$D'-l$ is odd, replace the denominator by
$2^{h+1}-h-3$. In this case there is also a separate charge
for the individual coordinates, given below.

Using the new trace lists at rank
$\max(1,\lceil(s-h)/2\rceil)$ after padding with zero marks
gives a genuine smaller coloring whenever this rank is below
the old one. In fact all larger ranks work too, even when
some traces become infeasible. One needs only the original
disjointness rule on the traces of the destination sites.
At base one a counterexample therefore has $s>h+10$ by
[rank five](Recovery-913f.md#what-is-established). At fixed
$D,h$ this is a finite bound on the number of coordinates.
There is no absolute cap here on the multiplicities of names.

## The shadows of the critical gaps

Merge as long as possible, testing the unchanged lists on the
new masks. A merge fails exactly at a pair of old disjoint
masks sharing a name with gap of size $l$ containing the pair
being merged. Such a gap is called critical. Every pair is
now covered. Bad names cannot be created by a merge, and all
points of a critical gap belong to every determining set of
the shared name. Otherwise one could fill a hole.

Work with a single name on a determining set padded to $D'$
points. Any disjoint masks on these coordinates with at most
$h$ holes can be completed by partitioning the other points,
so the projected predicate obeys the same rule. Take all faces
$[A,A+T]$ where $|T|=l$ and both $A$ and the complement of
$A+T$ are accepted. Every vertex strictly between these two
corners misses the name on both sides, since the gap to either
witness is then at most $h$.

Pair faces with their opposites, permitting a fixed face.
Join faces when their interiors share a vertex modulo
complement. In a connected component $G$ let $m_G$ count
distinct interior vertices modulo complement and let $b_j(G)$
count distinct $j$-sets of coordinates contained in some
varying set $T$ of that component. Then
$$
             m_G\ge \sum_{\substack{2\le j\le h\\j\text{ even}}}
                                      b_j(G).                     \tag{2}
$$
For odd $h$ one can add one to the right.

Indeed restrict to these interior pairs the constant and all
even sign monomials indexed by the counted sets. A combination
vanishing there restricts on any witnessing face to a function
supported on the base and top. Since degree is below $l$,
its values obey
$$
                    v_{\rm top}=(-1)^h v_{\rm base}.
$$
For odd $h$ the degree is at most $h-1$ and looking also at a
coefficient of degree $h$ shows both values zero.

For even $h$ they agree and the common value propagates.
Orient two touching faces so they share a vertex $Z$.
Their bases have equal size. Indeed the base of the first
lies below the top of the second and the opposite cross
inclusion holds as well. Both distances have to be at least
$l$ and their sum is $2l$. Crossing the first base with
the second top therefore gives another witnessing face with
$Z$ interior. The opposite faces have identical readings
of the even monomials. This proves propagation.

In descending degree the common value determines every
coefficient. For each counted set use any face on which all
its coordinates vary. The restricted coefficient is known,
and the only other terms contributing have larger degree.
The constant follows by evaluation. This proves (2).

If $D'-l$ is odd, select the face of each pair having smaller
base. No two selected interiors contain opposite masks.
Otherwise the two tops cover the ground and have sizes
summing to at most $D'+l-1$. Their accepted complements are
disjoint with at most $h$ holes. Thus touching faces already
share an actual vertex, and the cross-face is selected as
well. Use every degree from one to $h$, plus the constant.
The base value determines the top, and the cross-face
identifies the two base values even when the top has opposite
sign. The same argument proves
$$
                       m_G\ge\sum_{j=1}^h b_j(G).                 \tag{3}
$$

For $2\le j\le h$ count incidences of pairs in $j$-sets:
$$
 b_j(G)\binom j2\ \ge\ b_2(G)\binom{l-2}{j-2}.
$$
For any pair use just one witnessing face. Hence the right
side of (2) is at least
$b_2(G)(2^h-1-[h\text{ odd}])/\binom l2$.
The right side of (3) is at least
$b_1(G)+b_2(G)(2^l-2-l)/\binom l2$.

At opposite masks the demands add to $W+2u$, leaving at most
$h-1$ names missing on both. Average over a uniform mask.
Different groups for one name have disjoint interior events.
Thus summed over all groups and names,
$$
            \sum m_G\le(h-1)2^{D'-1},\qquad
            \sum b_2(G)\ge\binom s2 .
$$
These inequalities give the theorem. In (3) the extra term
$\sum b_1(G)$ is at least $s\lceil(s-1)/(D'-1)\rceil$, by
counting partners of every point. This was decisive in the
[ten-coordinate argument](Crossing-Faces.md#counting-events-outside-the-band).

## Every pair can be blocked at exact demands

The restriction on $D$ has content. For fixed $h\ge2$ and
arbitrarily large $s=2r+h+1$, put a unit mark at every point.

* With demand $|X|$ there is a system on **all masks** using
  $s+1$ names.
* With demand $1+|X|$ there is one using $s+h+2$ names.

Both meet every demand exactly. In both examples, for every
$l$-set $T$ and every $p\notin T$, the name indexed by $p$
occurs on disjoint masks leaving precisely $T$. The two
masks have equal size $r$. Consequently tying **any** pair
of coordinates forces erasures in at least $s-2$ distinct
point names, even on just the $r$-sets of the new ground.
The second construction is at the conjectured price, and
the first has base zero. These are tests of the merger
operation alone.

Choose two disjoint blocks $C,D$ each of odd size $4h+3$.
For each $(T,p)$ partition $K-T$ into two $r$-sets $A,B$,
with $p\in A$ and $(C\cup D)-T\subseteq A$. Take all the
$A$'s at mutual difference $|A-A'|\ge 2h+2$. This is possible
greedily. Each test allows exponentially many choices and
only polynomially many are forbidden by earlier tests.
We may even repeat each test $2^r$ times for all sufficiently
large $r$, since the available number per test before the
exclusions is $\Omega_h(4^r/\sqrt r)$ and one fixed $A'$
excludes only $O_h(r^{4h+2})$ choices. The $B$'s meet
pairwise since they lie outside both blocks. They are
distinct since $B=B'$ would imply $|A-A'|\le l$.

Start each mask with its point names. For base one also give
one ordinary name, using the first available in this order:

* strict majority of $C$, then strict majority of $D$,
* one of $h-1$ designated points outside the blocks, if present,
* a default name.

Two disjoint defaults leave at least one hole in each block
and $h-1$ further holes. Thus these ordinary names are proper.

For each test add $p$ at $B$, dropping its ordinary name
(or, for base zero, dropping an arbitrary point of $B$).
Suppress $p$ at every $p$-containing $X\subseteq A\cup T$
with $|(A\cup T)-X|\le h$. These are all the old uses of $p$
that could conflict with the new one. The suppression rows
have size at least $r+1$. No row is suppressed twice since
$$
 |(A\cup T)\cap(A'\cup T')|
                   \le r-(2h+2)+2l=r .
$$
Every such row has both strict majorities. Pay all suppressions
with the $D$ name, still unused there, or in base zero with
one additional name on the same rows. This keeps the lists
proper and exact. The $A$-rows keep their original point
names. Thus both required uses of $p$ survive.

With just one copy of each test the base-zero example has
total probability $O_h(s^{2h+2}/2^s)$ of missing a **point**
name across a complementary pair. Indeed only the edited
masks and their complements can contribute. A test changes
$O_h(s^h)$ masks and there are $O_h(s^{h+2})$ tests. So even
vanishingly small exceptional regions can prevent every
direct merge.

The example admits a global repair. Restore the point stars
on the merged ground, giving the new point both corresponding
names. At base one choose two new disjoint odd blocks and
$h-1$ further designated points there, and use the same
ordinary rule. This explains why a conflict count by itself
does not prove an incorrect price.
