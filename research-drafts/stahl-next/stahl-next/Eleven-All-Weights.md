# The eleven-point overlap with all four columns marked

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

The following profile is impossible for **arbitrary nonnegative
integer weights**, with no bound on the number of outside points.

Let $X$ have size four, let $Y$ be its complement, and suppose
intersecting families cover the five-sets $S$ to demand $1+e(S)$.
Make the following assumptions on restriction to $Y$.

* There are $h=e(X)$ absent families, four families with empty
  core and three with four-point cores $R_1,R_2,R_3$.
* $R_1\cap R_2=\{d\}$ and $R_3$ is disjoint from the first two.
* All remaining families have singleton core, with counts
  $e_u-1_{u=d}$ at $u\in P=R_1\cup R_2\cup R_3$ and
  $1+e_v$ at every $v\in Y\setminus P$.

Here the core is the common intersection **only of members
contained in $Y$**. A mixed member may miss the center, in
which case every member on $Y$ must meet that mixed member.
Write $e(T)$ for the sum of weights in $T$. We allow a positive number of
singleton families at $d$. No maximality is required.

In particular, under the [three-row hypotheses](Upper-25-Three-Rows.md#theorem)
on a deficient four-set without a five-extension choice at
$n\ge16$, at least **four** families must have two or more
extensions among the families present on $Y$. Indeed three
or fewer would force exactly the profile above.

This removes the unmarked-column hypothesis in the
[direct theorem](Five-Lift-Direct.md#theorem).
Use the [two-facet degree](Eleven-Parity.md#reading-a-critical-pair)
and [actual row permissions](Sixteen.md#use-the-actual-row-extensions).
Two changes matter. A choice on seven low points handles an
outside singleton at the double point. A common ordering of the
first columns and the rich lists forces two equal labels among
the four private points whenever a pair error survives.

## A low label chosen before the comparisons

Write $Q=P-d$, with disjoint blocks
$U=R_1-d$, $V=R_2-d$, $C=R_3$ of sizes $3,3,4$.
For every seven-set $L\subset Q$ put $T=Q\setminus L$.
Call a triple $J\subset L$ suitable when

1. $d+(L\setminus J)$ contains no row,
2. $T\cup p$ contains no row for every pair $p\subset J$.

These triples exist and are connected by one-point exchanges.
Moreover **every triple of $L$ shares a pair with a suitable
one**. To verify this, require $J$ to meet each whole block
contained in $L$. These are exactly the first conditions. If
$|C\cap T|\ge2$, impose the further upper bound
$|J\cap C|\le |C\setminus T|-1$, the second condition. There
are no other constraints. A triple can miss at most one
required block, since its complement in $L$ has size four.
Any excess over the upper bound is at most one. If both defects
occur, exchanging a point of $C$ into the missing block fixes
both. If only one occurs, insert a point of the missed block
by dropping a redundant point, or replace the excess point by a
point outside $C$, respectively. The bounds are intervals on
three disjoint block counts. To connect two suitable triples,
move one point at a time from a block in surplus to one in
deficit, then make replacements within blocks.

Fix a pair $p_0$ of a suitable triple with $L\setminus p_0$
also containing no row. If $C\subset L$ just take a pair
containing a point of $C$. Otherwise any pair works.
For the low side $L$ in the nonsmall labeling use an ordinary
name of $L\setminus p_0$. This depends on the side alone, as
required in [the negative-flag calculation](Eleven-Parity.md#reading-a-critical-pair).
Use $h(B)$ from $B+d$ even if that site receives a row name.

## Activity without the singleton test

At a critical pair $(A,B)$ let $I=P\setminus(A\cup B)$ have
size three. Use $w(T)=1_{d\in T}$ here. By the degree
calculation each $A+i,B+i$ uses exactly $1+w$ ordinary
names for its site, hence all singleton families at its points.
The three $B+i$ exclude all but at most $w(A)$ ordinary names
at a mixed site on $A$. Each $B+v$ for $v$ off $P$ in $Y$
can use at most $w(B)$ ordinary names by the $A+i$ and has
no row name. So all its singleton families are compulsory.
This rules out all singleton help from outside $A$ on mixed
sites whose traces are contained in $A$. The same comparisons
work on the other side. Thus both four-sets are active in the
[sense of the comparison proof](Eleven-Parity.md#activity).

On dropping $d$ from $A$, the missing fourth ordinary name is
excluded too, by equation (1) of the degree calculation. It
occurs on a low site inside $B\cup I$ or on $B+d$. At pairs
the [eleven-cycle count](Five-Lift-Direct.md#pairs-by-an-odd-cycle)
excludes help from any further singleton. In particular **all
pairs in $A$ and $B$ are active**, without a clearness condition.

It remains to prove activity at a triple $T=A-u$ on a clear
subface with opposite side contained in $B$. The only possible
extra singleton is centered at $u$. If it serves a mixed site
on $T$, then $B+u$ needs at least $2+w(B+u)$ ordinary names.
This site and every $T+i+j$ for distinct $i,j\in I$ have no
row help, by clearness. For $k\in I$ compare $B+u,B+k$
with the disjoint site $T\cup(I-k)$. When $k\ne d$ the two
demands at $B+u$ and $T\cup(I-k)$ sum to four or more, so
**all ordinary names of $B+k$ must occur at $B+u$**.

* If $d\in B$, these names exhaust four and $B+u$ can use
  only three. If $d\in T$, the three distinct names cannot
  fit the two available places.
* If $d\in I$, the two low names fill $B+u$ and the other two
  fill $B+d$. This leaves none for $T\cup(I-d)$.
* Suppose $u=d$. Now $B+d$ uses exactly the three names $g_i$
  of $B+i$ and each $T+i+j$ must use the fourth name $c$.
  Put $L=B\cup I$. For every suitable triple $J\subset L$,
  the high site $S=d+(L\setminus J)$ needs three ordinary names.
  Indeed $S$ is disjoint from the mixed site on $T$ served by
  the particular singleton family at $d$ under consideration.
  Of the $e(S)-1$ singleton families centered on $S$, that one
  is therefore unavailable. The remaining supply $e(S)-2$
  falls three short since no row fits. Hence the three
  sites $T\cup p$ for pairs $p\subset J$ all use the same
  single ordinary name. By connectivity and a pair shared with
  $I$, it is $c$ throughout. But the chosen low label on $L$
  comes from a site disjoint from $T\cup p_0$, so is not $c$.
  Also $h(B)\ne c$, contradicting equation (1) of the degree
  calculation.

This proves all the activity required for the rich-triple
comparison and its projection.

## Order the lists and the first columns together

Let $\mathcal K$ be the $h$ absent and three row names, and
$k_i$ the name of $R_i$. Put $K_0=\{k_1,k_2\}$. Use arbitrary
column order on $X$, with weight $w=e_1$ on the first column.
As in [the comparisons](Eleven-Parity.md#comparing-columns-and-triples),
retain exactly $1+e(J)$ names of $\mathcal K$ at each active
trace extended by $J\subseteq X$. Use $V_j(A)$ for column $j$
at an active four-set. For an active pair $F$ put
$$
       L_j(F)=\mathcal K\setminus
       \{\text{retained names on }F\cup(X-j)\}.
$$
It has size $2+e_j$ and contains every $V_j(A)$ with $A$ avoiding
$F$. Each actual row name on a site in $Y$ avoiding $F$ is in
$L_j(F)$ too. Write $P_1(F)$ for the union of all those first
columns. On a pair in a rich triple supporting both $\alpha$
signs we have $P_1(F)=L_1(F)$, of size $w+2$.

Call a list of size $w+2$ containing $K_0$ special. For $y\in C$
record
$$
        J_y=P_1(yd)
$$
if $yd$ is active and this union is special. Leave $J_y$
undefined otherwise. All choices of retained names are made
before the following two orders are fixed.

1. For $\beta$ put the special lists first, in **decreasing
   order of multiplicity among the four records** $J_y$.
   Break ties arbitrarily, including among lists of multiplicity
   zero. Put all other lists after these. As before the greater
   list wins when both triples are rich.
2. For $\alpha$ compare first columns so that among the
   $(w+1)$-subsets of special lists, those containing both
   members of $K_0$ rank below those containing just one.
   In the latter case the first column determines its unique
   special list by adjoining $K_0$. Rank these columns in the
   same order as their lists. Break any ties and extend to a
   total order on the first columns, then use the remaining
   columns lexicographically.

For $H<G$ special, a first column in $G$ containing just one
member of $K_0$ therefore beats **every** first column in $H$.

## Which signs can reach a private pair?

Apply [the chain check](Eleven-Parity.md#the-chain-check) and
[the ordered projection](Sixteen.md#separate-each-ordered-comparison)
with these orders and actual tips. The comparison argument only
requires the list sizes $2+e_j$ and the two-column bounds
$2+e_i+e_j$, valid here. In the projection $H<G$ now have
size $w+2$. Formula (1) there, its cancellation at clear faces
and the row cones apply unchanged. Every nonzero term starts
at $(D,F)$ of sizes three and two with $P_1(D)=H,P_1(F)=G$
and comes from $q(D,E)$ with $E\supset F$ rich of list $G$.
All pairs of both triples have the corresponding lists.

Write $b_{xy}(H,G)$ for the full-square bit of this projected
part at an ordered private pair. Their sum over $H<G$ is the
original symmetric obstruction $e_{xy}$. We do not assume
symmetry of the individual parts. The two groups of three
private points give zero by [the two edge readings](Sixteen.md#the-three-private-points-in-a-row-through-the-double).
For $x,y\in C$ the [two-path cancellation](Sixteen.md#the-four-private-points-in-the-third-row)
gives zero whenever $G$ misses either row name in $K_0$. Indeed
the only use there of the list size was to decide if such a
name is missing. Consequently any nonzero part has $G$ special
and hence $H$ special too.

**Read the two row signs negative at $(x,y)$.** The immediate
enlargements contributing to this edge can only be
$$
           (xz,y)\quad(z\in C-\{x,y\}),\qquad(x,yd).
$$
No source of a nonzero part can come through $(xz,y)$.
Otherwise the positive triple $D$ in the source contains $xz$.
Both $R_1+y,R_2+y$ are actual sites in the respective row
families, as the part is nonzero. Hence $K_0\subseteq L_j(xz)$
in **every** column. Every critical pair $(A,B)$ above $(D,E)$
therefore satisfies
$$
                  V_j(B)\cap K_0\ne\varnothing
$$
since $V_j(B)$ misses just one name from $L_j(xz)$.
Using any $j\ne1$ and disjointness, $V_1(A)$ cannot contain
both members of $K_0$. But $V_1(A)\subset G$ and $V_1(B)\subset H$.
Thus $V_1(A)$ contains exactly one member of $K_0$ and always
wins by the order chosen above. Opposite $\alpha$ signs are
impossible, contradicting $q(D,E)=1$.

Only $(x,yd)$ remains, where the pair on the negative side
of a source must equal $yd$. This proves
$$
                b_{xy}(H,G)\ne0\quad\Longrightarrow\quad
                J_y=G.                                         \tag{2}
$$

## Four records cannot suffice

Fix $x$ with $J_x$ defined and a special $G\le J_x$. For each
$H<G$ read both row signs **positive** in the part $(H,G)$.
The immediate source $(xd,y)$ cannot contribute for any $y$,
since it would require $J_x=H$. Every remaining contribution
comes through $(x,yz)$ and is counted equally at $(x,y)$ and
$(x,z)$, being the very same edge in both boundaries. Thus
$$
               \sum_{y\in C-\{x\}} b_{xy}(H,G)=0.                \tag{3}
$$
By (2) it is supported entirely on the group with record $G$.

If $e_{xy}=1$, symmetry and (2) give both records. Reverse the
ordered pair if necessary so $J_y=G\le J_x$. There is an $H<G$
giving a nonzero part, so $G$ is not the first special list.
By (3) there is a second point other than $x,y$ with record $G$.
An earlier list has at least the same multiplicity by construction.
If $J_x=G$ this needs at least six points. If $J_x>G$ it needs
at least five, counting $x$ too. Both contradict $|C|=4$.

There are no errors anywhere, contradicting the
[odd count](Eleven-Parity.md#the-last-pairs). This proves the theorem.

## Optional finite checks

The [label check](eleven_all_weights.py) verifies connectivity,
pair sharing and the existence of the low label at all 120
triples $T$. There are 18 to 35 suitable triples in each case.
It also tries all assignments of up to four record labels and
undefined entries. Among 348 unordered pairs left after excluding
the most frequent first label, none has the second witness (3)
would require. Run `python3 -B eleven_all_weights.py`.
