# Seven or eight extra labels and a single exceptional direction

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Frequent owners](Frequent-Owners.md#a-bounded-list-of-exceptions-outside-a-small-set-of-axes) ·
[Coupled samples](Deficit-Owners.md#several-roles-at-once) ·
[The cubical chain argument](Rare-Name-Grid.md#a-grid-lemma)

## The bound at seven and eight

On the $n$-cube give the axes arbitrary nonnegative integral
weights $w_i$. For $\Delta=7,8$ take $\sum w_i+\Delta$ binary labels opposite at
antipodes. Write $E$ for the output Hamming distance minus
the weight of the moving axes. Require $E\le 1$ on edges.
The first distance $r$ with $E\ge\Delta$ satisfies
$$
                        \boxed{r\ll\sqrt{n\log(2n)}}.            \tag{1}
$$
As usual this holds also on the middle layer, by restricting
to a matching cube. The point weights in each pair add.

Here a typical vertex can still have one error on an axis
outside the polylogarithmic list of owners. Project away this
error and the names recorded in the extraction. That permits
jumps of length two. The decisive point
is that **at one end of such a jump, every other direction
has length zero**. The total length around each square is
still at most four. This allows a cubical filling, provided
that the projected sets are still nonempty. An edge boundary
count resolves the latter issue.

## Comparing the two ends before the projection

Suppose (1) fails with the ratio tending to infinity. Put
$h=r^2/n$. Use the [typical assignment](Typical-Grid.md#a-typical-assignment-for-arbitrary-cubes)
and the notation of the [two requests](Frequent-Owners.md#extracting-a-frequent-axis-or-name).
The readings of the remaining labels form $H$, the errors
on retained names form $T$, and the shortages are $\sigma_i$.
The length of $H$ and total shortage are bounded by a constant
$M$, and $|T|\le M$ except on a set of measure $e^{-\Omega(h)}$.

There is a polylogarithmic set $K$ of axes including all
short axes with the following properties outside a set
of vertices of measure at most $n^{-20}$. We also use a
polylogarithmic set $Q$ of names owned in $K$. Call a vertex
**mobile** if it has any error owned outside $K$, and write
$$
  T_K(x)=\{a\in T(x):i(a)\in K\},\quad
  S(x)=(H(x),T_K(x)),\quad S_0(x)=T_K(x)-Q,
$$
with $i(a)$ the owner of name $a$. On the good vertices

* the typical bounds hold and at most one error is owned
  outside $K$,
* on every edge outside $K$ with two good mobile ends,
  the distance in $S_0$ is at most two, and is zero if
  the distance in $S$ is at most one.

Here and below an edge outside $K$ changes a bit outside
$K$.

Perform the [frequent owner extraction](Frequent-Owners.md#keeping-the-total-list-small)
on two roles at once, as in the
[coupled version](Deficit-Owners.md#building-the-classes).
Take a uniform ordered edge, so both roles are uniform.
Take the union of their two sets of errors for the tests
of a frequent name or owner, and record both bits on a point
entering $K_0$, the local list of axes. When a name enters
$Q_0$, record its presence in the error set of each role.
Only boundedly many positive tests and refinements occur
per branch, and each negative test reduces the mass by a
factor at most $1-\eta/\log(2n)$. Discarding small
classes as there leaves polylogarithmically many classes
and exceptional probability at most $n^{-24}$.
Take $K,Q$ to be the unions of all $K_0,Q_0$ respectively.
Discard the ends of exceptional edges, at a cost at most
$2n\cdot n^{-24}$.

In each class and role $j$ record
$$
     F_j=T_j\cap Q_0,\quad H_j,\quad
     u_j=\#\{a\in T_j-Q_0:i(a)\in K_0\},\quad
     v_j=\#\{a\in T_j:i(a)\notin K_0\}.
$$
Each terminal class of positive retained mass passes the
two probability bounds of the [simultaneous request test](Frequent-Owners.md#simultaneous-requests-for-bits)
for the union of the unrecorded names and the union of their
outside owners. Use two independent samples of the *edge*.
Each requests matching bits on its outside owners from a
chosen role of the other, or each requests opposite bits.
The proof of [requests under coupling](Deficit-Owners.md#requests-under-an-arbitrary-coupling)
applies with entropy deficiency at most
$\log(1/\Pr(A))$ on any event $A$, since each role here
is a uniform binary cube vertex. The resulting two large
families project to sets of at least the same measure in the
respective roles. Thus for either choice of roles we have
a close pair for the matching requests and a distant pair
for the opposite requests, with unrecorded names disjoint.

Using the same role twice gives
$$
                       2(u_j+v_j)\le\Delta-1\le7,\qquad
                       2(u_j-v_j)\ge1,
$$
as in the single-vertex proof. Thus $v_j\le1$. For two
mobile ends, both $v_j$ must be one, and both $u_j$ two.
If the original edge is outside $K$, the prescribed bits
on $K_0$ agree. The close comparison between **different**
roles therefore gives
$$
           d_H(H_1,H_2)+|F_1\triangle F_2|+3+3\le\Delta-1.
$$
At seven this forces the same $H$ and the same $F$. At
eight one recorded bit can change. In both cases the sole
error outside $K_0$ at each end is still outside $K$, so
$I_j=T_{K,j}-Q_0$ has size exactly two. Consequently
$$
       d_H(S_1,S_2)=d_H(H_1,H_2)+|F_1\triangle F_2|
                        +|I_1\triangle I_2|.
$$
The last term is **even** and dominates the distance
in $S_0$, since $Q_0\subseteq Q$. Also $|T(x)-Q|\le3$
at every good vertex by the same-role bound.

## One possible direction of change

Freeze $K$ at a choice of bits where the good vertices
occupy at least $1-n^{-20}$ of the remaining $m$-cube,
$m=n-|K|\sim n$. All edges considered below are in this
cube and have good ends. Put $B(x)$ equal to the singleton
of the mobile error, or empty if absent. On an edge $xy$
in direction $i$ we have
$$
 d_H(S(x),S(y))+
       \sum_{a\in B(x)\triangle B(y)}(1-2[i(a)=i])\le1 .       \tag{2}
$$
This is the [excess formula](Frequent-Owners.md#a-bounded-list-of-exceptions-outside-a-small-set-of-axes).

If $x$ is mobile and the owner of its error is not $i$,
then $S_0(y)=S_0(x)$. With $y$ nonmobile the sum in (2) is
one. With $y$ mobile the sum is nonnegative, so the distance
in $S$ is at most one and $I_1=I_2$. On any edge the
distance in $S$ is at most three. It can exceed two only
with two mobile ends, and even then the term
$|I_1\triangle I_2|$ is at most two. This proves the two
claims about $S_0$. A jump of two in $S_0$ requires at
least one mobile end with owner $i$, hence all other
directions at that end are constant in $S_0$.

## Why a rare name remains after projection

Within the frozen face every full word $(H,T)$ on good
vertices has a class of diameter at most $n-r\le m-r/2$.
Indeed for identical words the excess is zero and at
greater distance it must be positive. The class has
measure at most $e^{-h/8}$ by [bounded differences](Rare-Error-Entropy.md#classes-of-small-diameter).
Use probabilities on this face, and call a name outside
$Q$ rare if its probability of occurring in $T$ at a
good vertex is at most $e^{-\lambda}$, $\lambda=h/(32M)$.
There are at most $Me^\lambda$ more frequent names.
Thus the set $Z$ of bad vertices and vertices with no
rare error has measure at most
$$
       n^{-20}+2^M(1+|Q|+Me^\lambda)^M e^{-h/8}\le2n^{-20}.
$$
Let $R(x)$ be the rare errors with owners in $K$ at a
good vertex. Set $R=\varnothing$ elsewhere. It has size
at most three.

Let $A$ consist of the vertices outside $Z$ with $R$ empty.
They have one rare mobile error. Partition $A$ by that
name. Each part has measure at most $e^{-\lambda}$, so
the number of directed edges out of the respective parts
is at least $\lambda |A|/\log 2$ in total. Indeed a set
of $a$ vertices has mean internal degree at most $\log_2 a$.
This follows by induction, splitting into sizes $a_0,a_1$
and using that binary entropy at $a_0/a$ is at least
$2\min(a_0,a_1)/a$ to pay for the cross edges.

At most $m|Z|$ such exits hit $Z$. At most $|A|$ leave
on the mobile owner's axis. On every other exit $S_0$ stays
unchanged. The new vertex therefore still belongs to $A$
and has a different mobile name. By (2) that new name
must be owned by the direction just used. Charging this
edge to its end costs at most one per vertex in $A$.
Consequently
$$
                (\lambda/\log 2-2)|A|\le m|Z|.
$$
Thus $R$ is nonempty outside a fraction $O(n^{-19})$.

## Filling the split edges

Use the [random grid](Rare-Name-Grid.md#a-random-grid-inside-the-input-cube)
in dimension **four** with
$L=\lceil 32m\log(2n)/\lambda\rceil=o(m)$ steps per direction.
With probability $1-o(1)$ every one of its $(L+1)^4$ vertices
has $R$ nonempty. The chance of a shared name across any
fixed pair of points on opposite sides is at most
$3(m+1)e^{-L\lambda/m}$ by the
[conditional noise calculation](Frequent-Owners.md#a-grid-with-every-owner-frozen).
Sum over all pairs. Thus we may take a grid with both
properties. A unit square uses two distinct input axes.

Map the vertices to $R$ as subsets of the rare names.
Map an edge to a shortest path of sets from one end to
the other, adding before deleting. The path is nonempty
in the sense that all its sets are nonempty, even when
the path itself has length zero. It has length at most
two, uses sets of size at most four and uses only names
seen at its ends.

Around a square the total length is at most four. Indeed
a length-two edge has an end with the other incident
edge constant, by the direction rule for $S_0$ and projection
to $R$. There cannot be three length-two edges, since
the middle one would have no such end. With one or two
length-two edges the total is at most five, and the
length of a closed cube walk is even.

Use cubical chains modulo two. Each image boundary of a
square is now zero or a single square boundary. Fill it by
zero or the indicated square. From dimension three onwards
the [short-cycle argument](Rare-Name-Grid.md#a-grid-lemma)
works unchanged. Each boundary has at most $2k$ faces in
dimension $k-1$, so is zero or filled by a single $k$-face.
All vertices used occur on image edge paths of the original
cell, by induction through the boundaries. Thus the whole
map takes values in the subcomplex of sets of sizes one
through four, of dimension three. It preserves the side
conditions because a path uses only names from its ends.
The same [side-preserving composition](Rare-Name-Grid.md#a-grid-lemma)
would send the four-dimensional box chain to the unit
four-cube, impossible. This proves (1).

At nine extra labels a mobile end can have two or three
unrecorded inside errors. A stationary mobile error can
now coexist with the appearance of a new rare inside name.
The edge count needs a new argument at that point.
