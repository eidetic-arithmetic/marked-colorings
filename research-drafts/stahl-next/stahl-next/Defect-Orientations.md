# Orienting the equal-colored pairs of a restriction

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Two spare points](Two-Spare-Paths.md#necessary-configurations-at-a-first-failure) ·
[Four fixed points](Four-Fixed-Points.md#one-balanced-restriction-suffices)

## An obstruction in every pair of anchors

Let $h$ be an antipodal signing of the $(k+1)$-sets of $2k+2$
points. Fix any two points $a,b$ and write $M$ for the remaining
$2k$ points. On $k$-sets in $M$ put
$$
                 F(X)=h(X+a),\qquad G(X)=h(X+b)=-F(\bar X).
$$
Call $X$ a defect if $F(X)\ne G(X)$. The two members of each
defect pair $X,\bar X$ have the same type. Use $A$ when $F=+$
and $B$ when $G=+$. Thus these are exactly the equal-colored
complementary pairs of $F$, distinguished by their color.

Suppose the one-change theorem holds at rank $k$, and $h$ fails
at rank $k+1$, with $k\ge6$. The following conditions hold
**for each choice of $a,b$**.

1. In the graph on all defect vertices joining opposite types
   at Johnson distance **less than** $\lfloor(k-1)/2\rfloor$,
   there is a connected component containing a complementary
   pair. In particular there is an alternating walk to a complement
   by these short steps.
2. In each type separately there are at least
   $\lceil\log_2 k\rceil$ complementary pairs. In fact, write
   one representative of each pair as a binary row of length $2k$.
   Among the columns no pattern occurs
   three times.
3. Counting both types, at least
   $\lceil(3k-1)/2\rceil$ complementary pairs are defects.

The underlying lifting test below needs the one-change theorem
only for a **single signing** constructed from the representatives.
Thus it can also be iterated on a particular input.

## Choosing representatives

Choose one representative of each defect pair, independently
in both types. Define $g$ on the $k$-sets of $M$ by taking $+$
on the representatives, $-$ on their complements and the common
value of $F,G$ elsewhere. This is antipodal.

For adjacent representatives $X,Y$ of different types call the
pair blocked if
$$
        h((X\cap Y)+a+b)=h(X\cup Y)=-.                           \tag{1}
$$
The complementary edge is blocked only when both displayed
signs are positive at the original edge.

Say that $X,Y,Z$ are an alternating triple when the endpoints
have the same type, the middle has the other type, and
$$
                 d(X,Y)+d(Y,Z)=d(X,Z).
$$
Here and throughout, vertices of a triple are distinct.

**Lifting test.** Assume $g$ has a one-change path to a complement.
Either of the following sufficient conditions gives one for $h$.

* No edge of representatives is blocked and every alternating
  triple of representatives has $d(X,Z)\ge k-1$.
* All representatives of different types have distance at least
  $t=\lfloor(k-1)/2\rfloor$, where $k\ge6$.

By rotating the path for $g$ and complementing vertices as they
pass the end, take a geodesic $Y_0,\ldots,Y_{k-1}$ entirely positive.
At each site we may carry either anchor if there is no defect,
and the indicated anchor at a defect. If just one type occurs,
or neither occurs, use a common anchor. This gives a positive
geodesic of length $k-1$ for $h$, which
[suffices](Cut-Paths.md#relation-to-instability-in-consensus).

If the types encountered, skipping the sites with both choices,
change just once, exchange the anchors at any intervening site
with both choices. When the two runs touch, use two steps there
through either set in (1) that is positive. Both are common
neighbors of the prescribed ends of this two-step interval.
The exchanges use distinct points, since the anchor exchange
and the affected step use disjoint pairs.

The same argument suffices on either strip of $k-1$ sites
obtained by dropping one end, provided the types change exactly
once there. Indeed the anchor change adds a step to the $k-2$
steps remaining. If the full sequence changes types at least
twice, either strip still contains both types. Under the first
condition neither strip can contain an alternating triple, so
we are done.

Under the second condition $t\ge2$, so there are no touching
runs of opposite types. For odd $k$ we have $2t=k-1$ and the
first condition applies. For even $k$ we have $2t=k-2$. If both
strips contain alternating triples, the triples must occur at
positions $0,t,2t$ and $1,t+1,2t+1$, respectively. Positions
zero and one have the same type, so positions one and $t$ have
different types at distance $t-1$, impossible. This proves the
test.

## Two choices from the defect data

To obtain conclusion 1, suppose all components of the graph there
are distinct from their complements. In each pair of components
select type $A$ throughout the first and type $B$ throughout the
second. This picks exactly one representative from each defect
pair, and the second lifting condition applies.

For conclusion 2, suppose three columns are identical in type
$A$. Choose the type $A$ representatives containing all three
points, and the type $B$ representatives containing at most one.
The two types are at distance at least two. No alternating triple
is possible, since going between its endpoints through the middle
would have to change membership of some one of the three points
twice. Indeed each of the two steps between types changes at
least two of the three points. This proves the column assertion
by the first lifting condition. Interchange the types to get the
other assertion. With $u$ defect pairs of one type the number of
columns is therefore at most $2\cdot 2^u$.

## Counting defect pairs in both types

Construct a directed graph on $M$. For any adjacent defects $X,Y$
of types $A,B$ respectively satisfying (1), draw the arc $i\to j$
if $Y=X-i+j$. Here we use **all** defects before choosing
representatives.

Every point has an outgoing and an incoming arc. Indeed for any
$i$ choose the type $A$ representatives containing $i$ and the
type $B$ representatives omitting $i$. No alternating triple is
possible since membership of $i$ would change twice. By the first
lifting condition some edge is blocked and gives an outgoing arc.
The reversed choices give an incoming arc.

The next argument uses only this directed graph and the
complement rule in (1). Let $N$ be the total number of defect
pairs. Represent these pairs by their distinct vectors $v_X$ in
$$
                       V=\mathbb F_2^M/\langle\mathbf1\rangle .
$$
Every arc $i\to j$ gives a difference $e_i+e_j$ of two vectors,
one of each type. Oppositely directed arcs between $i,j$ require
**two different** unordered pairs of vectors. Indeed for fixed
defect pairs the only two adjacent choices of lifts are
complementary edges, which cannot both satisfy (1).

Ignore directions and let $c$ be the number of components,
with $p$ of size two and $q$ of size three. All components have
size at least two. Let $d$ be the affine dimension of the $N$
vectors. Then
$$
               d\ge 2k-c-1,                                      \tag{2}
$$
since the edge differences before quotienting span all vectors
of even weight in each component, by taking sums along paths.

Write $L$ for the space of affine relations among the $N$ vectors,
so $\dim L=N-1-d$. For each component of size two the repeated
difference gives a relation on four distinct vectors. The same
holds for a component of size three with any bidirected edge.
Otherwise such a component must contain a directed triangle.
The three corresponding differences sum to zero. Their three
edges on the defect pairs are distinct and bipartite. The set of
odd-degree vertices among these edges is nonempty, since three
distinct edges in a bipartite graph cannot form a cycle. Its size
cannot be two, by distinctness of the vectors. Thus it gives a
relation of size four or six. Furthermore at least one of the
three differences joins two vertices of the relation. The three
edges are disjoint, form a star, or consist of two meeting edges
and one disjoint edge, since a path of three edges would leave
just two odd-degree vertices.

In this way, for each of the $p+q$ components choose one relation
and one component edge difference between two members of its
support. Choose a basis of their span starting with a basis of
the size-two components' relations. Write $u$ for the number of
basis relations taken at this first stage and $v$ for the number
added. We claim that
$$
               p-1\le2u,\qquad p+q-1\le2u+4v.                   \tag{3}
$$
In either collection the selected component differences are
independent before quotienting, by disjointness of components.
Their rank drops by at most one in $V$.

To see the upper bounds, join indices when they belong to the
same basis relation. The vector space spanned by differences
within the resulting components has dimension at most the sum
of $s-2$ over the basis supports of sizes $s$. Indeed each such
support has affine dimension at most $s-2$, and differences
telescope along chains of intersecting supports. Any one of the
original relations has its support in a single component. Its
restriction to each component is itself an affine relation,
by the basis expansion, and any nonempty such restriction must
contain at least four indices. The whole support has size at most
six. This proves (3), first with the initial basis alone and
then with the full basis.

Combining (2) and (3) gives
$$
          N\ge 2k-c+u+v
            \ge 2k-c+\frac p2+\frac q4-\frac12
            \ge \frac{3k-1}{2}.
$$
The last inequality uses $2k\ge2p+3q+4(c-p-q)$. This proves
conclusion 3.
