# When members of profile 4211 are never adjacent

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Take a proper four-coloring of five-sets on twelve points.
Use [rainbow four-sets and their transitions](Separated-Four.md#the-test).
Suppose the only profiles are $5111$ and $4211$, in the sense
that either or both may occur. Suppose **no transition joins
two members of profile $4211$**.

**Every color occurs on at least 90 sites.** In particular,
an example beating 90 with intersecting misses and at least
two singleton colors at every rainbow four-set would have to
exhibit profile $3311$ or two adjacent members of profile $4211$.

The large color at a member is the one of multiplicity five
or four. At profile $4211$ call the color of multiplicity two
the small color. The proof uses a local computation on just
36 words. Its other ingredient is a rule for propagating a
pair of colors even through regions where just one of the
two is repeated.

Assume some color occurs fewer than 90 times. Work in a
nonbipartite component, which exists by
[interlacing](rainbow-pairs.md#theorem). We may assume it
contains profile $4211$, by the
[matching cut for profile 5111](Rainbow-5111.md#the-result).
Our goal is to show that two colors have singleton parts
throughout this component. The
[two-pair theorem](Two-Rainbow-Blocks.md#the-test) then gives
the contradiction, taking the rare color as the fourth.

## The local computation

At a $4211$ member $A$ every neighbor has profile $5111$.
Consequently the four [interior words](Limited-Rainbows.md#a-word-for-each-interior-point)
are identical. Their common value at each transversal is the
large color of the corresponding neighbor.

**At every such $A$ this common word is constant or it depends
only on the small color's representative, giving the small
color on one choice and a singleton color on the other.**

Here is the verification. Use [the checker](isolated_4211.cpp)
with the word generation, symmetry and site lists of
[the limited profile proof](Limited-Rainbows.md#propagating-the-maximum-profile).
The exterior parts are in order $4,2,1,1$, so the choices of
the small color alternate in the word. Retain the least word
in each orbit. Set aside the two forms in the assertion.
For every other word force its value in all four rows and
propagate the lists.

Once all four colors are seen at a four-set, its sorted
partial counts must fit coordinatewise under at least one
allowed profile. Equivalently the second count is at most
two and the third at most one, since at most eight extensions
are present. Delete any candidate whose addition alone would
violate this condition, including the first occurrence of
a fourth color. At a fully specified $4211$ member, for
each transversal intersect the lists of the four sites
obtained by extending the opposite member by an interior
point. Replace each of those four lists by the intersection.
This uses the agreement of the four rows there.

Propagate singletons by disjointness and repeat until stable
or a list is empty. Use the
[binary count and complete branching](Rainbow-4211.md#the-finite-dichotomy).
Every word outside the two forms forces a contradiction or
90 sites of each color. Run with assertions enabled.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra isolated_4211.cpp -o /tmp/isolated4211
leancap-run /tmp/isolated4211
~~~

There are 546 words and 96 symmetries, giving 36 orbits.
Four orbits have the forms set aside. All other orbits together
take 557 recursive calls, with at most 357 for any one orbit.

## The nonconstant word closes a bipartite component

A constant word giving a singleton color $h$ is impossible
in our component. Indeed let $z$ represent that color at $A$.
Every neighbor has $A+z$ as its large part, so its neighbors
are all five four-subsets of $A+z$. Each of the five members
retains the labels outside $A+z$, by varying the transversal
at $A$ and returning with the appropriate point of $A+z$
as representative of $h$. Thus all five have profile $4211$
and the same eight neighbors, closing a complete bipartite
component.

Suppose now the nonconstant word occurs. At $A$ write the
parts as
$$
                  P,\quad \{b,c\},\quad\{d\},\quad\{e\}
$$
in colors $i,j,k,l$ respectively. The choice $b$ gives
large color $j$ at the neighbor, the choice $c$ large
color $k$. Put $T=A+b$ and use
$$
 X_x=T-x,\qquad Y_u=(P-u)+c,\qquad Z_{u,x}=(P-u)+x
                    \quad (x\in T,\ u\in P).
$$
Initially the $Y_u$ have large color $j$ and the $Z_{u,b}$
large color $k$. The neighbors of each $Y_u$ are all the
$X_x$. Thus at every $X_x$ the points of $P$ have color $i$,
and $x,d,e$ have colors $j,k,l$. The color at $c$ remains
to be determined.

For $x\ne b$ the member
$$
                   D_{x,b}=T-x-b+d
$$
is obtained by returning from $Z_{u,b}$ with $x$ instead
of $d$. It has all of $P$ in $i$, and $x,c,e$ in $k,j,l$.
Its extension by $b$ is $X_x+d$ in color $k$. In particular
$Z_{u,x}$ is a neighbor of $D_{x,b}$, with $u,e$ in $i,l$.
Both witnesses avoid $X_x+c$, so this last site has color
$j$ or $k$.

Let $J$ consist of the $x$ giving color $j$ there. It contains
$b$. For every $x$ outside $J$, the member $X_x$ has small
color $k$ and singleton color $j$. One neighbor $Y_u$ has
large color $j$, so its word must be nonconstant by the
constant singleton exclusion. Choosing $c$ in place of $d$
now gives the neighbor $(P-u)+d$ of large color $k$, with
$x$ in color $j$. Since $j$ is singleton there, at most
one $x$ is outside $J$.

For every $y\in J$ the $Z_{u,y}$ have large color $k$.
For $y=b$ we know this. Otherwise they are neighbors both
of $X_y$, with representative $d$ in $k$, and of $D_{y,b}$,
which contains $d$. The four points of $D_{y,b}$ all have
the large color at $Z_{u,y}$, proving the claim.

For $y\in J$ and $x\in T-y$ return from $Z_{u,y}$ to
$D_{x,y}=T-x-y+d$. Its parts in order are
$$
                 P,\quad \{c\},\quad\{x,y\},\quad\{e\}.
$$
Indeed $y$ extends it to $X_x+d$ and the other labels follow
by the return, varying $u$. Thus $Z_{u,x}$ is its neighbor
with $y$ in color $k$. For each $x$ there are at least three
such $y$, so the large color at $Z_{u,x}$ is $k$. This
forces $Z_{u,x}+d$ to have color $k$ since $d\in D_{x,y}$.
It avoids $X_x+c$. Hence $J=T$.

The fifteen members $X_x,D_{x,y}$ now have all their neighbors
among the twenty-four $Y_u,Z_{u,x}$. The neighbors of $Y_u$
are the five $X_x$ and those of $Z_{u,x}$ are $X_x$ and
the four $D_{x,y}$ with $y\ne x$. This closes another
bipartite component. We have proved that every $4211$ member
of our component has a constant word giving one of its two
repeated colors.

## Neighbors of a member of profile 5111

Let $A$ have large color $i$, with five representatives $P$
and singleton points $y_h$ for $h\ne i$. Write
$$
        B_v=P-v,\qquad f_a(v)=c(B_v+a)\quad(a\in A).
$$
Here $c$ denotes the coloring. For any row $a$, once some
$f_a(v)=j\ne i$ all its values are $i$ or $j$, by the
two-coordinate word restriction. Put $d_a=\#\{v:f_a(v)=j\}$.
The return
$$
                          D_a=A-a+y_j
$$
has $i$ at the $d_a$ points giving $j$ in the row, $j$ at
the others and at $a$, and the remaining two singleton
labels unchanged. This follows by returning from $B_v$
with $a$ replacing $y_j$ when $f_a(v)=j$, or replacing $v$
when $f_a(v)=i$, as in the
[matching cut proof](Rainbow-5111.md#when-the-large-color-changes).
In particular $d_a\in\{1,2,4,5\}$.

First suppose $A$ has a $4211$ neighbor $B_v$. Its repeated
colors are $i$ and some $j$, since its constant word gives
$i$. Take $a$ with $f_a(v)=j$. Now $D_a$ is a neighbor of
$B_v$, so it must have profile $5111$ with large color $i$.
Thus $d_a=5$ and the entire row is $j$. Consequently **every**
neighbor of $A$ has $j$ repeated. Every $4211$ neighbor has
the same two repeated colors $i,j$, and every $5111$ neighbor
has large color $j$. In particular $A$ cannot have a neighbor
of profile $5111$ with the same large color.

Next suppose all the neighbors of $A$ have profile $5111$.
The four rows are identical. Unless all neighbors keep large
color $i$, all changes go to one color $j$. Let $r$ count
the changes. Then $r=1,2,4$ or $5$ by the row rule. The case
$r=5$ closes a complete bipartite component as in the
[matching cut proof](Rainbow-5111.md#when-the-large-color-changes).
A neighbor changing to $j$ has as its neighbors $A$ and all
four $D_a$. If $r=1$, those $D_a$ have profile $5111$ with
large color $j$. If $r=2$ or $4$, they have profile $4211$.
Thus a change from $A$ can lead to a member adjacent to
profile $4211$ exactly in the latter two cases.

## Propagation through an unchanged edge

Suppose $A$ has only $5111$ neighbors and $r=2$ or $4$
changes to $j$. Write $V\subset P$ for the $r$ choices
giving the change. Fix $w\in P\setminus V$. We claim

* $B_w$ has only $5111$ neighbors of its own large color $i$,
* every one of those neighbors has only $5111$ neighbors,
  with two or four changes, all to $j$.

The first section of the neighbor analysis already excludes
a $4211$ neighbor at $B_w$, since $A,B_w$ have the same
large color. Its neighbors besides $A$ are
$C_a=A-a+w$, for $a\in A$.

Take any $v\in V$. At $D_a$ the points of $V$ are in $i$,
those of $P\setminus V$ in $j$. Its word is constant $j$
by the neighbor $B_v$. Using $v,w$ as representatives gives
$$
                       Y=(P-v-w)+a
$$
of large color $j$. The three $y_h$ for $h\ne i$ keep their
respective colors at $Y$. Indeed $y_j\in D_a$ and the other
two are representatives. All three witnesses avoid $C_a+v$,
so $C_a+v$ has color $i$. As $v\in B_w$, this is the large
color at $C_a$. This proves the first assertion.

Now $C_a$ also has no $4211$ neighbor, because of the edge
to $B_w$. It retains the three singleton points $y_h$ by
this transition. Using those points and $v$ at $C_a$ gives
exactly $Y$. Hence at least the $r$ choices $v\in V$ change
the large color to $j$. The possible counts give the second
assertion.

## Closing the pair of colors

Start at a $4211$ member with repeated colors $i,j$. On
moving to an adjacent $5111$ member its large color is in
this pair, and the neighbor analysis assigns it the same
pair. From there a step to another $4211$ keeps the pair.
A step to a $5111$ changes to the other large color and
also keeps the pair whenever the new member is adjacent
to a $4211$, by applying the same rule in reverse.

If that new member has only $5111$ neighbors, its edge
back gives a change to a member adjacent to a $4211$.
It must have two or four changes, all within the same
pair. All those changes lead back to members adjacent to
a $4211$. Every unchanged edge leads, by the propagation
just proved, to a member all of whose neighbors have two
or four changes within this pair. Thus these steps exhaust
the component without ever introducing a third repeated
color. The two remaining singleton colors are constant
along each edge. The two-pair theorem applies, as required.
