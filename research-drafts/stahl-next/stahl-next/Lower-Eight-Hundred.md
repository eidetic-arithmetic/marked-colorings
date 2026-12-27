# Four-set coverage from 800 members

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) on sixteen
points, **some class has size at most 799**.

For an intersecting family $F$ on sixteen points let $A(F)$ consist
of the four-sets with at least four extensions in $F$. Its error
is the minimum of $|A(F)\setminus I|$ over intersecting families $I$
of four-sets. We show that for **maximal** $F$ of size $f\ge800$ the
error is at most **thirteen**. We will also improve the bound to
eleven for $f\ge910$.

Use a maximum-degree point $x$, let $G$ be the $g$ members missing
$x$, and write $D=1365-f+g\le565+g$. Thus $D$ four-sets off $x$
are absent from the link at $x$.

## At most 57 exceptions

Let $H$ be the four-sets off $x$ with at least three extensions in
$G$. As in the [twelve-error proof](Lower-Extension.md#approximating-one-family),
all but at most eight four-sets disjoint from a given member of $H$
are absent from the link. We have $D\le622$. We prove $|H|\le13$,
so the star at $x$ works.

Suppose $|H|\ge14$. Two disjoint members force
$D\ge660-\binom74-16=609$. Two meeting just once force at least
574 absences. In either case a third distinct member adds at least
$64-8=56$ beyond these bounds. Indeed each of the first two has
a point outside the third and their union has at least three points
outside it. At least 64 four-sets avoid the third while meeting both
others by [the disjointness count](Lower-Extension.md#at-most-38-exceptions).
Thus all members meet pairwise in at least two points. Fix two
meeting in exactly two, since meeting in three always gives at most
twelve. Write $P$ for their common pair and $U$ for their six-point
union. **Every member outside $U$ contains $P$.** Otherwise the
four-sets disjoint from this member through a missing common point give
$$
       D\ge660-\binom94+\binom{10}3-24=630.
$$
This rule applies to any two members meeting in exactly two points.

In fact $P$ lies in every member. If fourteen members lay
inside $U$, every four-set using at most one point of $U$ would
avoid at least one of them. For each of the fourteen we may also
use all four-sets meeting $U$ exactly in its complementary pair.
This gives $D\ge630+14\binom92-14\cdot8$, impossible.

Write $U\setminus P$ as two pairs from the original two members.
If $W\subset U$ in $H$ misses a point of $P$, it must use the other
one and three of these four remaining points, since it meets each
outside member in at least two. Let $q$ be the remaining point missed
by $W$, and let $p$ be the partner of $q$. Each outside member $Z$
uses $P$, one of the three remaining points in $W$, and one point
outside $U$. Applying the rule to $W,Z$ and the member $P+pq$
(which uses $q$ outside $W\cup Z$) shows that this point of $Z$
in $W\setminus P$ must be $p$. Thus all outside members use
$T=P+p$, and $W$ has just two possibilities since $p$ determines
$q$. Inside $U$ there are at most eight members, six through $P$
and these two. At least seven members therefore contain $T$,
including $P+pq$.

Among the $\binom{12}4=495$ four-sets avoiding $T$, a set in the
link misses at least three of those seven members. Thus at most
$\lfloor7\cdot8/3\rfloor=18$ such sets are in the link. The original
member missing $p$ and the member $W$ each miss a different point of
$T$. Each forces at least $\binom93-8=76$ further absences meeting
$T$ exactly in its missing point. This gives $D\ge629$, proving the
claim that $P$ is common.

Remove $P$ from the members of $H$ to get a graph on thirteen points.
It has no three disjoint edges since only 68 four-sets on thirteen
points meet all three, giving $D\ge715-68-24=623$. Thus its maximum
degree $r$ is at least five. Indeed if $r\le4$, a maximum matching
of two edges leaves at most $2+4\cdot3=14$ edges overall. For
equality each endpoint would have three neighbors off the matching,
so one matched edge could be replaced by two. A smaller matching
gives a smaller bound. Remove a vertex of degree $r$. What remains
has no two disjoint edges, since $r\ge5$. Hence it is a star or a
triangle.

There are at least 93 four-sets on the thirteen points in the link,
since $715-622=93$. For a vertex $v$ of graph degree $a$, those
avoiding $v$ must be vertex covers of a graph on the other twelve
points. Use edges $ij$ with $P+vij\in G$. At least $a$ vertices
of this graph have degree at least three. For $a\ge7$ there are
at most eighteen covers of size four, and for $a\ge8$ at most ten.

To verify the cover bounds, fix any four-vertex cover $C$. At least
$a-4$ high-degree vertices are outside it, each with at least three
neighbors in $C$. A cover missing at least two points of $C$ must
contain all these outside vertices. This gives at most nine choices,
or one for $a\ge8$. Also at most one vertex of $C$ can have at most
one outside neighbor. Indeed two such vertices could supply at most
two incidences to these outside vertices, which need at least one
each from the two. Thus at most eight covers miss exactly one point
of $C$, giving the bounds including $C$ itself.

If a triangle remained after removing the maximum-degree vertex, then
$r\ge11$. Among choices through this vertex, at most $3\cdot9+1=28$
meet all three triangle edges and at most $3\cdot8$ further choices
can be in the link, too few even with the ten avoiding the vertex.
Otherwise the graph is covered by two vertices. Both are needed
since $|H|\ge14$. Each has degree at most $r$, so $r\ge7$. When
$r=7$ both have degree seven, giving at most
$\binom{11}2+2\cdot18=91$ choices in the link. When $r\ge8$, at
most ten choices avoid the first vertex, and among choices through
it at most $\binom{11}2+9$ meet two prescribed edges of the
remaining star, which has at least two edges since $r\le12$. The
total even with $2\cdot8$ additional choices is just 90. This
proves the thirteen-error bound for $g\le57$.

## From 58 exceptions to a common pair

We give the details of the integer tests in
[lower16_800.cpp](lower16_800.cpp). Use the
[shadow notation](thirteen.md#excluding-high-diversity)
$K(a,k,t)$ for the minimum $t$-shadow size at $a$ sets of size $k$.
All later comparisons can be reproduced with

```sh
g++ -std=c++17 -O3 lower16_800.cpp -o /tmp/lower16_800
/tmp/lower16_800
```

The shadow on complements off $x$ gives $K(g,10,4)\le D$. Use
the [two largest exception degrees](size-369.md#testing-both-largest-degrees)
on fifteen points off $x$. For a degree $d$ in $G$ let
$$
    A(d)=\max(K(d,10,4),K(g-d,9,4)),\qquad h(d)=K(g-d,9,3).
$$
Then $A(d)+h(d)\le D$ and $d+A(d)\le1001$ by maximum degree at
$x$. This implies $d\le286$. For two points of degrees $d,b$ and
codegree $r$, set $a=d-r,c=b-r,u=g-d-b+r$. Lower bounds for
absences in the link at $x$ avoiding both, using just the first,
just the second, and both are
$$
\begin{aligned}
 N&=\max(K(r,k,t),K(a,k-1,t),K(c,k-1,t),K(u,k-2,t)),\\
 Y&=\max(K(c,k-1,t-1),K(u,k-2,t-1)),\\
 Z&=\max(K(a,k-1,t-1),K(u,k-2,t-1)),\\
 B&=K(u,k-2,t-2)
\end{aligned}
$$
with $(k,t)=(10,4)$. In each part take shadows of the four types
of complementary sets after removing both distinguished points,
using just types containing the prescribed points. Require the sum
at most $D$, and also $d+N+Z,b+N+Y\le1001$.

Use $565+g$ for $D$ in these tests. Fix a largest degree $d$.
The other fourteen degrees sum to $5g-d$ and their codegrees
against this point sum to $4d$. Their $h$ values sum to at most
$4D-h(d)$. For every linear form `ratios` on the degree and
codegree, bound its sum by fourteen times its minimum and maximum
on the allowed pairs, with degrees at most $d$. Likewise bound
the sum of $h$ minus linear forms `slopes` from below. In each
pool discard degrees that would make the required sum impossible
even with all others at the cap.

For $287\le g\le409$ this forces $g\ge370$ and $d\le231$.
Then the whole maximum degree is at most $1365-K(370,10,4)=440$,
and every other degree at most $231+364-K(370-231,9,3)=375$.
For $g\ge410$ the whole maximum is at most 431 by the same
shadow. In both ranges every degree is at least $l=f-671$
by the [fifteen-point theorem](wide-fifteen.md#theorem), since
a projection with at least 672 members has a degree of at least
448. Use [degree variance](Sixteen-Triangles.md#large-small-classes)
$$
          \frac{1001}{182}(490f^2/4368-28f)\le
                  \sum_i d_i^2-25f^2/16
$$
for the whole degrees $d_i$. In the first range $l>375$ is impossible
because each of the fifteen other degrees is at most 375. For
$l\le375$ the sum of squares is at most
$440^2+(375+l)(5f-440)-15\cdot375l$.
Indeed $d_i^2\le(375+l)d_i-375l$ except possibly at the center,
whose excess is at most $(440-375)(440-l)$. In the last range
the variance is at most $(16m-5f)(5f-16l)/16$ with
$m=\min(431,f-410)$. Both comparisons fail.

For $58\le g\le286$ fix a second largest degree $b$ and codegree
$r$. Apply the same fourteen-point price test also against this
point. Repeat both tests on the thirteen remaining points with
degree cap $b$, sums $5g-d-b$ and $4d-r$ or $4b-r$, and budget
$4D-h(d)-h(b)$. The checker excludes every $r<g$. Thus $G$
has a **common pair**. The shadow test leaves only
$58\le g\le76$, $95\le g\le121$, or $140\le g\le286$.

## A triple family and its four-set covers

Remove the common pair $P$ from $G$ to get $g$ triples on thirteen
points. Let $J$ be the four-sets on those points in the link at
$x$, so $j=|J|\ge150-g$ since just 650 four-sets off $x$ touch
$P$. The triples and $J$ cross-intersect. By maximality every
triple meeting $J$ is one of the $g$ triples. Indeed its extension
by $P$ would meet all members.

At rank four try the triangle on $x$ and $P$. Every member of
$A(F)$ missing $x$ contains $P$. So the only errors come from
three-sets $R$ having at least two extensions in $J$. Such $R$
meet at least $g-8$ triples, since each triple avoiding $R$ must
contain both extension points. If $g\ge140$ there are at most
eleven such $R$. Otherwise two meet in at most one point, hence
at most $\binom{13}3-2\binom{10}3+\binom83=102$ triples hit both,
giving $g\le102+16$.

Now $g\le121$. If every triple degree is at most 38, test any
two vertices by the same four shadow expressions with
$(k,t)=(10,4)$ and use $715-j\le565+g$ as the upper bound.
For the two ranges starting at 58 and 95 this shows that any pair
meets at most 31 and 40 triples respectively. A three-set meets
at most half the sum for its three pairs. This gives fewer than
$g-8$ triples, so there is no error.

Otherwise there is a vertex $v$ of degree above 38. Every member
of $J$ must contain $v$, since a four-set meets at most
$\binom{12}2-\binom82=38$ edges in the link of $v$. By maximality,
all 66 triples through $v$ occur. The remaining $h=g-66$ triples
cross-intersect the $j\ge84-h$ triples obtained from $J$ by
removing $v$.

If $h\le10$, these $h$ triples are either through a fixed point
or inside a fixed four-set. Indeed two disjoint triples have only
72 three-set covers on twelve points. Two meeting in one point
have 87 covers, of which $\binom82=28$ are lost if a third triple
misses that point. Both bounds fall short of 74. The assertion
follows by considering triples meeting pairwise in two points.
Keep all of $A(F)$ except the members avoiding both $x,v$. This
is intersecting, since a member containing $x$ and disjoint from $P$
must contain $v$ to have two extensions in $J$. Each discarded member consists
of $P$ and a pair with at least two extensions among the $h$
triples. There are at most eleven such pairs.

For $29\le h\le55$, if one degree in the $h$ triples exceeds
27 then every triple on the other side contains that point by
$\binom{11}2-\binom82=27$. Thus $J$ contains a common pair
throughout and there are at most eleven errors for the rank-four
triangle. Otherwise apply the four shadow expressions with
$(k,t)=(9,3)$ and bound $220-j\le136+h$ on the sum. Every
pair meets at most 19 of the $h$ triples. Any error $R$ for the
triangle uses $v$, so the pair $R-v$ must meet at least
$h-8\ge21$ triples. This is impossible.

## At most eleven errors at size 910

Above 936 use the [one-error bound](Lower-Extension.md#all-colors-together).
For sizes 910 through 936 use the [900-member classification](Sixteen-Triangles.md#large-small-classes).
Only the cases of at most fourteen exceptions or a common triple
need attention. When $g\le14$, $D\le469$, so every two members
of $H$ meet in three points by the counting bound in
[the twelve-error proof](Lower-Extension.md#at-most-38-exceptions).
Twelve such members must all contain a fixed triple. They require
at least $12\cdot3/2=18$ exceptions, impossible.

For $g\ge15$ remove a common triple $T$ from the exceptions to
get a graph on twelve points. The only members of $H$ possible
come from $T$ and a vertex of degree at least three. If all twelve
occur, every two four-vertex covers of the graph share at least
three points. In fact any vertex outside their union has neighbors
only in their intersection. There are therefore at most nine
covers. Hence $f\le870+g+9$ and $g\ge31$. The shadow
$K(g,10,4)-g\ge456$ excludes $31\le g\le38$. Above 38 no
four-set covers the graph. In that case every member of $A(F)$
through $x$ meets $T$, since otherwise it could have at most the
three extension points in $T$. Thus $A(F)$ itself is intersecting.

## Combining the bounds

Repeat the [total charge comparison](Lower-Extension.md#all-colors-together)
assuming all classes have size at least 800. With the same $N,l,b$,
let $h$ count the classes below 830, and let $t$ count those of
size 910 through 936 outside the $b$ classes. At least
$u=\max(h,4-b)$ classes have size at most 839, including the $h$
classes. Thus $t+l+b+u\le N$. The charge constraint and error
bound become
$$
\begin{aligned}
 429N-220l+97u+10h+27(N-l-b-u-t)&\le5187,\\
 \text{total errors}&\le12N-11l-10b+h-t.
\end{aligned}
$$
Here every class outside the $l,b,t$ and the chosen $u$ has size
at most 909. The error bounds maximize at $121,113,104,96$ for
$N=12,13,14,15$ respectively. This contradicts
[the required 126](Lower-Extension.md#theorem).
