# Exact prices at three with a prescribed denominator

Put $d(X,Y)=|X\setminus Y|$ for lists of one size. For every integer $q\ge1$ there is a planar graph with two marked nonadjacent vertices $a,b$. At fold $s$ the **exact price** for two prescribed lists $A,B$ at these marks is
$$
           3s+\lceil d(A,B)/q\rceil .
$$
This includes all folds, overlaps, and named lists. The graph contains a triangle. With the marks joined the entire price sequence is $3s+\lceil s/q\rceil$ and the rise in fractional price is exactly $1/q$. The alternatives below each cost $O(1+\log q)$ vertices. Both graphs are 2-connected and stay planar after the edge is added.

* Treewidth at most three and maximum degree at most five, even after the edge.
* Maximum degree at most four and treewidth at most four, even after the edge.

The logarithmic order is necessary at every fixed width by the width denominator bound. In particular all positive denominators occur, with numerator one for the excess above three. The explicit costs below also bound pathwidth by an absolute constant, by using one entire piece per bag. The input edge and the output edge used in the drawings and decompositions are virtual. The final setting may make the last edge real.

## The three-list test

Use $3s+\delta$ names. For lists $A,B,U$ the two new vertices $R,S$ with triangle $URS$ and links $AR,BS$ test exactly
$$
                  |(A\cap B)\setminus U|\le\delta.
$$
Necessity counts the names outside the triangle. For sufficiency take $S$ outside $B,U$ containing $A\setminus(B\cup U)$. There are at least $s$ available names. At most $\delta$ members of $A$ lie outside $U\cup S$, leaving room for $R$.

Here is the doubling piece. With input $A,B$ and output $A,Z$ add eight vertices $Z,U,R,S,H,P,T,V$. Use the above test, a triangle $BHP$ with link $PZ$, and a second test with triangle $UTV$ and links $HT,ZV$. More generally let $B_1$ take the place of $B$ at $S$, and $B_2$ its place at the triangle $B_2HP$. Then
$$
             d(A,Z)\le d(A,B_1)+d(A,B_2)+3\delta .
$$
Indeed $|U\setminus A|\le d(A,B_1)+\delta$. Names of $Z$ outside $B_2$ miss $H$ at most $\delta$ times, and those in $H$ miss $U$ at most $\delta$ times. Count $Z\setminus A$ first in $B_2$, then outside it.

For $B_1=B_2=B$ the piece works for **any** lists with $d(B,Z)\le d(A,B)+3\delta$. Put $x=d(A,B)$ and $y=d(B,Z)$. Take $U$ with at least $(s-x-\delta)_+$ names of $A\cap B$ and at least $(y-2\delta)_+$ names of $Z\setminus B$. These disjoint requests fit by the inequality. Take $H$ outside $B$ covering all but at most $\delta$ names of $Z\setminus B$ and missing $U$ on at most $\delta$ names of $H\cap Z$. To do this omit up to $\delta$ of the names outside $U$ and fill outside $B\cup Z$. The list $P$ can now avoid $B,H,Z$. Both three-list tests extend independently.

Thus if the incoming pair permits exactly distance at most $q\delta$, the outgoing pair permits exactly $(2q+3)\delta$. For the extension choose $B$ between $A$ and $Z$ at distance $\min\{d(A,Z),q\delta\}$ from $A$. A list between two others is obtained by replacing the desired number of names in their difference.

## Restoring the ends

Use the following operation alone or after doubling. If the input pair is $X,Y$, add a triangle $YCD$ and a new vertex $W$ joined to $D,X$. The outputs are $C,W$. This increases the allowed distance by $\delta$. Indeed $|W\cap Y|\le d(X,Y)$, and at most $\delta$ names of $W$ lie outside $Y\cup C$. Conversely choose $D$ outside $C\cup W$. Choose $Y$ avoiding $C,D$ with $|Y\cap W|=(d(C,W)-\delta)_+$, and choose $X$ outside $W$ with $d(X,Y)=|Y\cap W|$. All these choices are possible by counting.

Start with a diamond (two triangles on a common edge), with its two tips as marks. Its allowance is $\delta$. After doubling apply the last operation with $X=A,Y=Z$. Both outputs always have degree two at the end of an operation. At doubling $A$ goes from two to three, $B$ from two to five and is finished, $Z$ starts at two. Restoring the ends leaves both $A,Z$ at degree four. All auxiliary degrees are at most four.

The two operations are therefore
$$
              q\longmapsto q+1,\qquad q\longmapsto 2q+4.
$$
Reduce any $q\ge6$ to $\lfloor(q-4)/2\rfloor$, using at most one further unit operation. This costs at most fourteen vertices per bit beyond the bounded start. Including the two virtual edges, the doubling piece fits a stack of triangles: start with $ABZ$, insert $U$ in it, then $R$ in $ABU$, $S$ in $BRU$, $H$ in $BUZ$, $P$ in $BZH$, $T$ in $UZH$, and $V$ in $UZT$. The extra edges of this stack are used only for width and drawing.

## Degree four

Use the planar splitter $S_8$ from the first paper, on vertices $0,\ldots,7$ with triangles $012,013,034,345,127$ and links $46,26$. Terminals $5,6,7$ have degree two. Even with $\delta$ spare names,
$$
             d(6,5)\le2\delta,\qquad d(6,7)\le2\delta .
$$
Count the names of 6 in triangle 345. They can occur only at 3 and outside 2, or at 5. But $d(3,2)\le\delta$ as they share two joined neighbors. For 7 use triangle 127 and $d(1,4)\le\delta$.

Conversely the two tips 5 and 7 can carry the same list $B'$ for **any** prescription of 6 with $d(6,B')\le2\delta$. Give 0 also $B'$. Partition the exterior of $B'$ into groups of sizes $s,s,\delta$ for 1, 3, and a reserve. Split $6\setminus B'$ between the first two groups, at most $\delta$ in each. Give 4 the first group and 2 the second, replacing the names in 6 by reserve names in each. This verifies all edges.

In the doubling piece take $6=B$, $5=B_1$, and $7=B_2$. The bounds above give the new allowance $(2q+7)\delta$. To attain it, take a list $B'$ between $A,Z$ at distance $\min(d(A,Z),(q+2)\delta)$ from $A$, then $B$ between $A,B'$ at distance $\min(d(A,B'),q\delta)$ from $A$. The two tips take $B'$. All degrees fit. With restoration the second operation now sends $q$ to $2q+8$. The cutoff for using this operation is ten, and it costs at most 21 vertices per bit. The splitter fits in the old disk about $B$ with the old input coming into 6 and the two output uses going to 5 and 7.

In the present larger piece, contraction of the connected exterior of the splitter gives an apex on its three tips. This already has width four. The [six-vertex step](tight-amplifier.md#a-six-vertex-step) achieves maximum degree four and treewidth three simultaneously by splitting a vertex of the Mycielski graph of a triangle.

## Bounds with the input and output taken into account

For $q\ge1$ the orders can be taken at most $4+14\lfloor\log_2 q\rfloor$ and $4+21\lfloor\log_2 q\rfloor$. If $q<2^{h+1}$ the same bounds with $h$ in place of the logarithm follow by induction. At $h=0$ use the diamond. In the bounded starting ranges $q\le5,9$ the order $4+3(q-1)$ suffices, using $q\le3$ if $h=1$. Otherwise reduce once.

The pathwidth bounds can be improved to four and five, respectively, **including** the closing edge. The following orders start by placing both inputs in one bag. Introduce the named vertices in turn and keep each previous vertex only while it has a later neighbor, also retaining the two outputs $C,W$ to the end. In the second line use the above numbering of the splitter and identify $6=B$.

* $U,R,S,W,H,P,Z,T,V,C,D$.
* $U,R,S,5,W,2,4,3,0,1,7,Z,H,P,T,V,C,D$.

The labels $0,1,2,3,4$ in this second line are internal to the splitter. Bags of at most five or six vertices suffice. The old and new paths concatenate since the common pair is present on both ends at the join. For comparison, width two excludes every joined price here (it has a proper three-coloring), and maximum degree three excludes $q>1$ by the gap $(3,4)$.
