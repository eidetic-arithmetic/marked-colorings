# A sharp bound from monochromatic swaps

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

In a partial proper three-coloring of the five-sets of twelve
points assume the misses are pairwise intersecting and every
six-set contains a colored five-set. For each miss $C$ color
the edges of its seven-point complement by the colors of their
complementary five-sets there. Call $C$ active if there is a
rainbow triangle. For active $C$ every $C+t$ with $t$ outside
$C$ uses a single color $c_C(t)$ on its colored sites, and all
three colors occur in this way. Indeed the edges at the three
vertices of a rainbow triangle force distinct singletons. If
two colors occurred at another point, its edge to one of those
three would have no color. Conversely the rainbow triangles
are precisely the transversals of these three parts.

**Suppose for each active $C$ and each $x\in C$, the points $t$
with $C-x+t$ missed have at most one color $c_C(t)$. Then at
least 90 sites are missed.** Strict majorities on disjoint
blocks of sizes $5,3,3$ attain 90 with this property. Indeed a
miss uses the spare and takes $2,1,1$ points in the blocks.
The only swaps preserving a miss are within one block.

There is no bound here on the number of misses lacking private
faces. For instance take disjoint blocks of sizes $6,3,3$.
Use strict majorities on the triples first. Of the remaining
sites color those taking at least four points in the six-block,
and those taking one of a chosen half of its triples, selecting
one of each complementary pair. This gives 90 misses. The
six-sets extending a miss get their colors according to the
block of the added point. Thus the hypothesis holds, including
when the ten unchosen triples form a design in which each pair
occurs twice. For such a design no miss has a private face.
For an explicit example on $\mathbb Z/5\cup\{\infty\}$ take the
five triples $\{\infty,i,i+1\}$ and the complements within
$\mathbb Z/5$ of the five pairs $\{i,i+2\}$.

The argument through the [count of layers](#counting-the-layers)
works without change for $k$-sets on $2k+2$ points with $k\ge2$.
It gives a finite test there by changing the sums of the
coordinates and the target in the last step.

## An odd walk before assuming monochromatic swaps

At an active miss $C$ let $T$ take one point $t_i$ of each
color $i$ outside $C$. Let $B$ be the complement of $C\cup T$.
Then $B+t_i$ has color $i$, by disjointness from colored sites
of $C+t_j$ for the other two colors. Work with the states
$(C,T)$, or equivalently $(C,B)$. The following moves are
reversible.

* Change one representative within its part at $C$.
* For $x\in C$ with $B+x$ missed, cross to $(B+x,T)$.
* For $x\in C$ with $B+x$ of color $i$, swap to
  $(C-x+t_i,T-t_i+x)$.

In the crossing case $(C-x)+t_i$ is colored for each $i$ by
disjointness from $B+x$. Its color is $i$. These witnesses make
$B+x$ active with transversal $T$. In the swap case $C-x+t_i$
is missed by comparison with $B+x$ and the other two witnesses
at $B$, which also give its rainbow triangle. Conversely, if a
neighboring miss is obtained by deleting $x$ and adding a point
of $T$, then $B+x$ is colored by disjointness from that miss.

**There is a closed walk with an odd number of crossings.**
Here are details of the parity argument. A signed face is a
pair of disjoint sets with opposite signs on the two sides.
Take all signed faces $(C,B),(B,C)$ of the states. Each face
obtained by deleting one entry from such a face has exactly
two completions. Deleting on the small side gives the two
choices of representative from a repeated color among the
four unused points. Deleting on the large side gives the
crossing or swap just described. Indeed in the swap case a
completion retaining $B$ must drop an unused point of color
$i$ at $B$, and a completion retaining $C-x$ as the small side
would require a missed extension of $B$. In the crossing case
there are no swaps and the reverse comparison gives uniqueness.
Thus each component under these moves is a cycle over
$\mathbb F_2$ on signed faces.

The total number of faces alternating from positive in any order
is odd. To see this use the
[dual cells](Private-Interlacing.md#chains-on-three-colors)
and their [alternating count](Private-Interlacing.md#counting-the-essential-components).
Here all cells of dual dimensions at most two are regular,
since there are no disjoint misses and every six-set contains
a colored site. In dimension three the only nonregular cells
are $(C,B)$ with $C$ missed, $|B|=4$, and their reverses.
For clarity, choose arbitrary representative colors on sets
containing colored sites. The all-positive part of the cycle
at $(C,B)$ has boundary the sum of the paths
$$
      c(C+t),\ c(C+t+u),\ c(C+u)
$$
over the three unordered pairs of unused points. Indeed flags
contributing an all-positive triangle must add only on the
positive side, and the edges through the last label cancel.
All three displayed colors avoid the color of $B+v$ for the
remaining unused point $v$. Thus each path reduces modulo two
to the edge between its endpoints, or to zero. The sum is the
boundary of the all-positive triangle precisely for three
distinct colors on $C+t$. This forces the triangle of unused
points to be rainbow at $C$, and conversely a rainbow triangle
forces these three distinct colors. The cycle is then the whole
octahedral cycle. This verifies the local input to the cited
alternating count in the present setting.

If every component were distinct from its reversal, pair them
up. The alternating count on such a pair is even by the
[word identity](rainbow-pairs.md#signed-faces-and-alternating-words)
summed over just one component, whose boundary vanishes.
Hence some face connects to its reverse. Following this path
without the signs gives the required walk, since just the
crossings change the sign on the larger side.

## Products of swap components

Now assume the monochromatic hypothesis. Write
$P_i(C)=\{t:c_C(t)=i\}$. Each possible swap $x\to t_i$ to
another miss is realized by the state move for **every**
transversal containing $t_i$. Indeed $B+x$ must be colored
and the move must use the unique possible color. Thus the
new miss $C'$ is active. Its three parts are unchanged except
for replacing $t_i$ by $x$ in part $i$. For $j\ne i$, varying
$t_j$ in the move keeps every point of $P_j(C)$ of color $j$
at $C'$, and the reverse move gives the reverse inclusion.

Two available swaps of different colors commute. Their deleted
points differ by hypothesis. Take a transversal containing
both added points. In the witnesses at $B$ one can replace
both representatives by the two deleted points while retaining
three colors. Their complementary five-set is missed, giving
the simultaneous swap. In particular a swap of one color
preserves the entire list of available swaps of each other
color, by the same argument in reverse.

Join the active misses by swaps, fixing one component $J$.
It is a product. More precisely, put
$$
 S_j=\bigcup_{C\in J}P_j(C),\qquad
 R=U\setminus\bigcup_j S_j
$$
where $U$ denotes the ground set. The $S_j$ are disjoint.
Indeed two consecutive swaps of different colors in a path can
be interchanged, since the second was already available before
the first. From a base member, group the swaps in a path by
color in any order. Each sequence of one color can be performed
alone, and any such sequences for different colors can be
combined. A point attainable in two different exterior parts
would therefore occur in both simultaneously. This proves
disjointness, and also proves that the intersections $C\cap S_j$
can be chosen independently. All members contain $R$ and
$P_j(C)=S_j\setminus C$.

For $z\in C$ call the set of points to which it can be swapped
its list. A nonempty proper subset of $P_j(C)$ is called a
partial list of color $j$. **At most one color has any partial
list in $J$.** By the product property two different such
colors could be realized at the same member $C$, on points
$x,z$ of colors $i,j$. Choose representatives $t_i,t_j$ outside
their lists. Both $B+x,B+z$ are missed. They differ by a swap
of some color $h$. Now change $t_i$ to a point $u$ on the
list of $x$. At the new $B'=B-u+t_i$ the site $B'+x$ is
colored but $B'+z$ is missed. Thus the swap $u\to t_i$ of
color $i$ is available at $B+z$ and fails at $B+x$. It follows
that $h=i$, and similarly $h=j$, a contradiction.

If color $j$ has no partial list, its factor on $S_j$ is a
full layer. Indeed a point of $C\cap S_j$ with empty list
cannot acquire a list after one swap. This is immediate for
a swap of another color. After a swap $z\to t$ of color $j$,
a newly full list would allow replacing the point by $z$,
so it could already have been exchanged for $t$. A permanently
empty list would put the point in $R$. Thus all exchanges in
this factor are available.

## Assigning the remaining points

When a partial list occurs, denote its color by $i$ and include
$R$ in $S_i$ from here on. This gives a partition into three
blocks, including the points with empty lists. Put
$$
                 b_j=|C\cap S_j|,\qquad s_j=|P_j(C)|.
$$
Thus $|S_j|=b_j+s_j$ and only block $i$ can be missing swaps.
Call $i$ the distinguished color of $J$.

Here are the cases with no partial list. All factors before
including $R$ are then full. Crossings are possible exactly
at the points of $R$.

* If $R$ is empty this component cannot occur on an odd walk.
* If $R=\{x\}$, crossing always keeps $x$. All layers on the
  other blocks, of sizes $s_j-1$, are obtained on crossing, by
  varying the member and representatives. Their exterior parts
  agree with the same blocks since they agree at each chosen
  representative, which can vary over the unused points in its
  block. More explicitly, with the small side $B$ fixed, choose
  any $t_j\in S_j\setminus B$ and let the rest of those blocks
  form $C-x$. At $B+x$ the point $x$ has empty list, since
  $B+u$ was colored for every other $u$ outside $B$.
  Therefore these two products are closed under all moves.
  An odd walk requires $b_j=s_j-1$ in every block, giving
  $\prod_j\binom{2b_j+1}{b_j}\ge90$ by $\sum b_j=4$.
* If $|R|\ge2$, after crossing at $x\in R$ the list of $x$
  at $B+x$ is exactly $R-x$. It is nonempty and partial,
  since the three representatives are outside this list.
  All these crossings lead to the same swap component. One
  can change $x$ within $R$, change any representative, and
  interchange a representative with a point of $C$ in its
  block. These operations connect all choices, and at each
  step $B+x$ changes by at most a swap. Assign the distinguished
  color of this neighboring component to $J$, including $R$
  in its block as before.

In the remaining argument use the odd walk given above outside
the first two cases. Each component on it has a distinguished
color $i$, with $b_i\ge1$. Its other two factors are full.

## Counting the layers

Consider a crossing
$$
                  C=A+x,\qquad D=B+x
$$
with representatives $T$. Use $i$ for the distinguished color
at $C$ and $h$ at $D$. Let
$$
 L=\{z\in C:B+z\text{ missed}\},\qquad
 M=\{w\in B:A+w\text{ missed}\},\qquad
 u=|L|,\quad v=|M|.
$$
Here $x\in L$. The points of $L$ are in block $i$ at $C$,
since all other blocks allow every swap. The points of
$\{x\}\cup M$ are similarly in block $h$ at $D$. At $C$ the
list of $x$ is exactly $M$, in block $i$, and at $D$ it is
$L-x$, in block $h$. For $z\in C\setminus L$, the color on
$B+z$ is its block at $C$ by the swap rule, and its exterior
color at $D$. The same applies in reverse. The representatives
keep their colors. Thus **the partitions agree except that
$W=L\cup M$ goes from block $i$ to block $h$**.

If $i=h$ the blocks are unchanged, and on the other side
$$
                b'=s-\mathbf1+e_i,\qquad s'=b+\mathbf1-e_i,       \tag{1}
$$
where $e_i$ denotes the unit vector at $i$. If $i\ne h$ call
the crossing a transfer. Both $v\ge1$ and $u\ge2$ hold for
a transfer, as proved below.

Remove $W$ from the blocks, which now agree. The counts of
$C,D$ on the three remaining blocks, and their sizes, are
respectively
$$
 p=b-u e_i,\qquad q=s-\mathbf1-v e_i,\qquad n=p+q+\mathbf1.
$$
The new counts and profile are
$$
               b'=q+(v+1)e_h,\qquad s'=p+\mathbf1+(u-1)e_h .     \tag{2}
$$
Each end of a transfer contains in its component a full product
on the four blocks $W$ and the three remaining blocks. The
respective sizes of these products are
$$
           \binom{u+v}{u}\prod_j\binom{n_j}{p_j},\qquad
           \binom{u+v}{v+1}\prod_j\binom{n_j}{q_j}.              \tag{3}
$$

To prove this, keep the two components fixed, so $W$ is fixed
by their partitions. Within $W$ the shared point $x$ can be
exchanged with any point on either side, keeping the other
member unchanged. Indeed $B+z$ is missed for all $z\in L$,
and $A+w$ for all $w\in M$. These exchanges connect all
distributions of the $u-1,v,1$ points among the two exclusive
sides and the common point. In each remaining block one can
exchange its representative with any point exclusive to either
side of that block. For example change $t_j$ to $z\in B\setminus M$
of exterior color $j$ at $C$. This keeps $B-z+t_j+x$ missed,
since $z$ is outside the list $M$ of $x$ at $C$ and the
other two representatives are unchanged. Thus the new endpoint
stays in the same component. The reverse argument covers the
other side. These exchanges give every distribution on the
remaining blocks too, proving (3).

If $v=0$, then throughout this product at $C$ all of $W$ lies
in $C$, and the list of each of its points is empty. Indeed
any one can serve as shared point in the same crossing, and
there its list is empty. The other blocks outside $W$ are
full, with every exchange available within each. No further
swaps are possible since a swap must stay in its color block.
Thus the component has no partial list, with common set $W$.
By the preceding assignment such a component cannot transfer.
The reverse argument rules out $u=1$.

## The finite test at rank five

Use a graph of states $(i,b,s)$, remembering only the
distinguished color and the two vectors. Here $\sum b_j=5$,
$\sum s_j=7$, $b_i\ge1$ and $s_j\ge1$. Give each state the
lower bound
$$
                    d(i,b,s)=\prod_{j\ne i}\binom{b_j+s_j}{b_j}
$$
from the full factors of any component there. A crossing gives
an edge by (1) or (2). In (2) use $2\le u\le b_i$ and
$1\le v\le s_i-1$ since $t_i$ is outside $M$. Raise the bounds
at the two ends of this edge to at least the respective values
in (3). On a simple cycle count the maximum of the two incident
bounds at each vertex. Distinct states count disjoint sets of
misses since a swap component has a unique state.

Suppose there are fewer than 90 misses. The odd closed walk,
projected to its successive crossings, gives an odd closed
walk in this graph. It contains a simple odd cycle, possibly
a loop, costing less than 90. Even if the original walk uses
different swap components on successive visits to the same
state, the maximum of the two incident bounds is valid.

Run the [finite check](mono_swaps.py) with assertions enabled.

~~~sh
leancap-run python3 -B mono_swaps.py
~~~

After discarding states costing at least 90 and nonloop edges
whose ends already cost 90 together there are 648 states and
1,362 directed edges. The depth-first search starts paths at
their least vertex, stopping as soon as the cost reaches 90.
It checks that there is **no simple odd cycle of length at
least three** of cost below 90. There are 30 states with loops.
By (1) these are balanced, meaning
$$
           s=b+\mathbf1-e_i.
$$
Only three of them allow any transfers. For those three
$b_i=5$ and the possible $(u,v)$ are $(2,4),(5,1)$, up to
permuting the colors.

## Closing the balanced layers

The odd walk must therefore use a crossing between components
of the same balanced state. We show that neither component
of such a crossing can have any transfer under the strict
bound of 90.

In the only remaining case $b_i=5$ the distinguished block
has ten points and the other two have one each. For any member
$E$ of a component here, every neighboring five-set $F$ in its
ten-point block is either missed itself or has its complement
in the block missed. Indeed write $F=E-x+t_i$ and take the
other two singleton representatives. If $F$ is colored then
$B+x$ must be missed by the swap rule, and this is the stated
complement.

A transfer with $(u,v)=(2,4)$ would give all 60 members taking
two points of the six-set $W$ and three of the other four
points in the block. All 120 sets taking three of $W$ and two
of the other four neighbor this layer. They form 60 complementary
pairs and therefore force at least 60 further misses.

A transfer with $(u,v)=(5,1)$ instead puts all five-subsets
of $W$ in the component. Their exchanges within $W$ are all
available. The proof of (3) realizes every choice of such a
five-set, every shared point in it and every representative
$t_i$ in the other four points as a crossing to the same
transfer component. Thus none of these exchanges out of $W$
is available. These six members exhaust their swap component,
and all its crossings are transfers. This rules out a crossing
preserving the balanced state there.

Consequently starting with the balanced crossing and continuing
by swaps and crossings, the blocks and state stay fixed. Write
$Q$ for all attained intersections with the distinguished block,
of size $2b_i$. Each $E\in Q$ occurs with every choice in the
two other layers by the product property. For a neighbor
$F=E-x+t_i$ inside this block, either the swap is available,
giving $F\in Q$, or the crossing is available, giving its
complement in $Q$. Thus $Q$ together with its complements is
closed under all single exchanges and covers the layer.
The number of misses is at least
$$
                   \tfrac12\binom{2b_i}{b_i}d(i,b,s)\ge90,
$$
where the last inequality is checked on the loop states.
This proves the theorem.

## The remaining local obstruction

For a four-set $A$, consider all points $x$ with $A+x$ missed.
On each pair $x,z$ of these points choose a color represented
in $A+x+z$. This gives a Gallai coloring, meaning no rainbow
triangle. Indeed the complementary five-set of $A$ and any
three such points is colored by pairwise intersection of the
misses, and its color is forbidden on all three edges. A
failure of the monochromatic hypothesis therefore requires
an active $A+x$ whose row in this Gallai coloring has two or
more colors. All entries in that row are forced by activity.
