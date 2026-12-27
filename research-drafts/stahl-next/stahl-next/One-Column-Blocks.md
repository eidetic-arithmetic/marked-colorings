# One extra name with any number of disjoint blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $n\ge12$, with $N=n-1$ ordinary points and a marked point
$v$. Take **any number of mutually disjoint blocks of ordinary
points**, leaving any number of points outside them. Distinguish two
kinds.

* An ordinary block $Q$ has size four, with at most one exception
  of size three.
* A marked block $H$ has size at least two. If an ordinary block
  has size three, every marked block has size at least three.

For a five-set $S$, start with demand $1+\mathbf1_{v\in S}$.
Subtract one for each ordinary block contained in $S$, and one for
each marked block with $H+v\subseteq S$. Disjoint sites must have
disjoint palettes. The minimum number of names is **$n-7$**.
The upper bound follows by an ordinary Kneser coloring and a star
at $v$. In particular a marked site containing two prescribed
pairs of ordinary points may be given no names at all.

This extends the [one-column theorem](Upper-25-One-Column.md#theorem).
We retain the positive simplex calculation, but only need fillings
through sides of sizes five and four. Ordering the blocks consecutively
then removes all remaining terms in the count.

## The signed count can stop early

Suppose $b=n-8=N-7$ names suffice. Choose one name $f(S)$ for each
allowed ordinary site, meaning a five-set containing no ordinary
block. Write $P(A)$ for the names chosen on sites avoiding $A$.
A four-set $T$ is good if it contains no block of either kind.
Then
$$
                         |P(T)|\le b-2
$$
for every good $T$, by the demand at $v+T$. We need no bound at a
bad four-set. An ordinary set without an allowed site has size
at most five, since six points cannot contain two ordinary blocks.
If $A$ is such a five-set, it contains an ordinary block $Q$,
and $A-x$ is good for every $x\in Q$. In particular $|P(A)|\le b-2$.

Use [dual cells](rainbow-pairs.md#images-of-the-dual-cells) over
$\mathbb F_2$ on the ordinary points. At a nonempty signed face
$(A,B)$ the cell dimension is $d=N-|A|-|B|$. The permitted complex
has positive names in $P(B)$ and negative names in $P(A)$, with
opposite signs of the same name incompatible. We give $d$-chains
$F(A,B)$ commuting with sign reversal. Write $Z(A,B)$ for the sum
of the chains at all immediate enlargements.

We will have $\partial F=Z$ at all faces of total size at least
nine and positive cell dimension. At $d=1$ use reduced cycles,
since the boundary consists of two vertices counted modulo two.
At $d=0$ some side has an allowed site because $N\ge11$.
At size eight the required
boundary is therefore a cycle. If either side contains an allowed
site we use the ordinary labeling below. In all other cases except
two bad four-sets, a side is either a good four-set or a blocked
five-set. Its list has size at most $b-2$. We can fill in dimension
$d=b-1$ since unequal lists give a cone and equal lists give a sphere
of dimension at most $b-3$. At two bad four-sets simply put $F=0$.

Put $F=0$ also at every smaller face. **Order the points with each
block consecutive.** At every alternating face of size eight the
boundary rule holds, since neither side can contain a block.
At every alternating face of size seven the sides have sizes four
and three. The four-set is good. No immediate enlargement can be
a pair of bad four-sets, since a four-set left unchanged stays
good. Hence $Z$ is a cycle. It has dimension $b-1$ in the permitted
complex, a cone or a sphere of dimension at most $b-3$. This
complex has dimension at most $b-1$ even in the cone case. Thus
the cycle is zero. At smaller sizes $Z=0$ by construction.

The [alternating-word calculation](rainbow-pairs.md#counting-interlacing-pairs)
sums the boundary rules only over alternating faces. Starting from
a single vertex it forces odd parity through dimension $N-1$,
impossible with $b<N$ names. It remains to justify the rules at
size at least nine.

## Choosing sites on larger sides

At a face with at least one allowed site choose a side having one,
equivariantly under reversal, and a site determined by that side
alone. Use its signed name as label. On such a dual cell take the
image of the subdivided cell under this simplicial map, dropping
degenerate simplices. On a flag opposite labels are compatible by
disjointness. This gives the boundary rule and the vertex condition.
An all-positive nondegenerate flag after its first label grows
only on the positive side, since otherwise a label repeats.

Fix one point $x_Q$ in each ordinary block $Q$. On a side containing
whole ordinary blocks omit **all** their fixed points when choosing
the site. This leaves at least five points whenever a site is
available. For one whole block the side must have at least six
points. For two or more, the blocks alone retain at least $2+3$.
Any five remaining points work.

If neither side has a site and the total size is at least nine, the
sizes are $55$ or $54$ up to order. Fill in this order. As usual
unequal palettes give a cone. For equal palettes the only possible
obstruction is a common list of size $d$, when the cycle is
determined by the coefficient of its all-positive facet. For
$55$ we also specify a choice at size $d+1$.

## Two blocked five-sets

Let the sides be $A,B$ containing ordinary blocks $Q,R$. Write
$x=x_Q,y=x_R$, and let $E$ be the $d=N-10=b-3$ unused points.
If the common list has size $d$, nonzero degree forces
$$
                  f(A-u+t)=f(B-w+t)=c_t
        \qquad(u\in Q,\ w\in R,\ t\in E)
$$
for distinct $c_t$. Indeed all immediate enlargements have sites.
The [degree calculation](rainbow-pairs.md#both-sides-full) replaces
the boundary map by any choice of these immediate labels, as the
old and new labels on each flag are compatible. A nonzero degree
requires a bijection on each side, coinciding at opposite vertices.

Here is the [rainbow contradiction](Upper-25-One-Column.md#a-forbidden-rainbow)
with extra blocks. In the three names outside the $c_t$, each
$B-w+u$ has name $\alpha_u$ independent of $w$, by comparison with
$A-u+t$ and the two names at $v+(A-u)$. Similarly $A-u+w$ has
name $\beta_w\ne\alpha_u$. For distinct $u,u'\in Q$ the site
$v+(A-u-u'+w)$ needs two names. It misses all $B-w+t$ and both
$B-w+u,B-w+u'$, so $\alpha_u=\alpha_{u'}$ and it uses the other
two names. Exchanging the sides shows that the third name $\gamma$
besides the common $\alpha,\beta$ occurs on every such column site
on either side. These demands are two since the points of $A$
outside $Q$ are fewer than the size of any marked block, and
similarly for $B$.

Take $|R|=4$, interchanging if necessary. Write $B=R+j$ and
$I=A\setminus Q$. Make $Q,R$ paths and put $j$ next to every
point of $I$ in a third path. Give every other block an internal
edge. Indeed, if it already has one, nothing is needed. If it
meets the third path at an endpoint, extend there to a free point
of the block. Such a point exists unless the block is contained
in the path, when it already has an edge by the size conditions.
A block meeting only the middle of a three-point path has size at
least three and hence two free points. These choices are compatible
by disjointness. Complete to a cycle, including $v$.

No stable ordinary site $S$ can use $\gamma$. If $j\in S$, then
$S$ misses $I$, meets $Q$ in at most two points covered by some
$u,u'$ and misses some $w\in R$. Thus it misses $v+(A-u-u'+w)$.
If $j\notin S$ use the other side in the same way. Remove $\gamma$.
All stable sites through $v$ still have a name since they needed
two. The resulting $n-9$ names contradict Schrijver's theorem.

For equal lists $C$ of size $d+1=b-2$, take a filling missing
both pure facets on $C$. Indeed $P(A-x)=P(B-y)=C$. Every positive
label misses the name of $B-y+x$ and every negative label misses
the distinct name of $A-x+y$. These names belong to $C$ by the
two list equalities. Cone to the negative vertex of the first
name. It is compatible with the entire boundary and the cone
misses both pure facets. This choice can be made on one orientation
and reversed on the other.

## A blocked five-set opposite four points

Let $A\supset Q$, $|A|=5$, $|B|=4$ and $x=x_Q$. Suppose
$P(A)=P(B)=C$ has size $d=b-2$, so $P(A-x)=C$.
A negative immediate enlargement having a site starts with a
negative label. If instead $B+t$ is blocked, its positive palette
$P(B+t)$ is contained in $C$ and equality is covered by the
preceding two-facet convention. Neither case contributes the
positive facet on $C$.

The positive enlargements give the subdivided simplex on the
unused points, with labels chosen on $A\cup J$ for each nonempty
subset $J$ of those points. All its labels omit $x$. If $B$
contains no ordinary block, $B+x$ is allowed, has name in
$P(A-x)=C$ and misses all chosen sites. This gives coefficient zero.

Otherwise $B\supset R$ for another ordinary block, and $y=x_R$.
Use the [positive simplex](Upper-25-One-Column.md#the-positive-simplex).
For each unused $t$,
$$
                    g(t)=f(B-y+x+t)\in P(A-x)=C .
$$
The site is allowed by the block sizes and disjointness. The face
omitting $t$ misses $g(t)$ among its labels. Replace the map by the
simplicial map $t\mapsto f(A-x+t)$, its old singleton labels.
On each proper face the linear homotopy misses the same $g(t)$,
so the prism formula preserves the top coefficient in the simplex
on $C$. A nonzero coefficient would require a bijection, with label
$g(t)$ at $t$. Now $v+(B-y+x)$ needs two names and misses every
$A-x+t$. Hence it uses both names outside $C$. But $A-x+y$ is
allowed and misses this column site and every $B-y+x+t$, leaving
no name. Thus the coefficient is zero, completing the proof.

## Application after payment

Suppose there are $l-5+a$ names on $l\ge13$ points with demand
$1+e(S)$ and weight $a$. Pay $a-1$ units by distinct prescribed
names incident at their respective points, dropping those names.
This leaves $l-4$ names and a single mark $v$. If four remaining
prescriptions, after removing $v$ where present, meet the block
conditions of the theorem, discard their names as well. The
remaining $l-8$ names contradict the theorem. The same argument
works if the four prescriptions can be shrunk to such blocks.

## Paying locally at every point

In the [residual table](Upper-25-Quartic-Budget.md#result) there
are $t$ prescriptions, $z=l-5+a-t$ unprescribed names, and each
point $y$ has degree $1+e_y+s_y$ in the prescriptions with $s_y\ge0$.
There is a useful shortcut when $t=a+3$, so $z=l-8$.

Choose one mark $v$. At each $y$ independently erase $e_y$
incident prescriptions, saving one unit at $v$, where we erase
$e_v-1$. Make these choices in the original list. Erasing the
same prescription at different points is harmless. At a site
$S$ at most $e(S)-\mathbf1_{v\in S}$ erased names could have
served, since each erased name requires its entire prescription.
The surviving prescriptions away from $v$ have total overlap
at most $s=\sum_y s_y$, counting all occurrences after the first.
Shorten them by deleting this overlap. The unprescribed names
must meet the new demands with all surviving prescriptions as
discounts.

In particular **$4t-l-a\ge2$**. Otherwise the total shortfall
of the original sizes from four, plus $s$, is at most one.
The surviving prescriptions are now disjoint off $v$ and have
size four with at most one triple. This contradicts the theorem.
For $t=a+3$ this gives $l\le3a+10$. The six numerical profiles
removed have $(l,a)=(17,2),(18,2),(20,3),(21,3)$.

## A triangle costs one extra name

There is also a direct proof for the
[exceptional triangle](Upper-25-Overlap.md#the-triangle) at
$t=a+4$. All excess incidences occur on the unmarked triangle,
whose three pair prescriptions use each vertex twice. Hence
all other prescriptions are four-sets disjoint from the triangle.
Erase locally off the triangle as above, retaining one mark $v$.
The remaining four-sets are disjoint outside $v$.

Replace the three pair names by one new name on all sites
containing at least two triangle vertices. This is an intersecting
family. Sites meeting the triangle in two vertices have lost
nothing. A site containing the whole triangle already has this
one new name, so it meets even the marked demand after a discount
of one for the triangle as an ordinary triple. Thus $z+1=l-8$
names meet the demands of the theorem with this additional block,
which is impossible. In the [claw case](Upper-25-Overlap.md#the-claw)
the theorem also works at $l-1=12$.

## Replay

Run `leancap-run python3 -B opposite_surplus.py`. Of the 339
profiles after the stable test, the [overlap bound](Upper-25-Overlap.md#result)
removes 115. For the grouping used by the script, when $t-a=j\ge4$
and $s\le j-3$, the overlap after full local payments can be
reduced to at most one by ignoring at most $j-4$ more prescriptions.
Each ignored prescription at a repeated point saves at least one.
Charge these names as unrestricted. A linear forest then suffices,
with at most $l-9$ names on the stable sites. Of the nine further
profiles with $j\ge4$, one uses the point deletion for $j=5$
and eight have exactly the three pairs considered in the overlap
proof. The local one-column bound removes six more profiles,
leaving 218. These counts concern numerical possibilities only.
