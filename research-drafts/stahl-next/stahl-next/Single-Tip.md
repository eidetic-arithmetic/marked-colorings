# Which exterior sizes can meet at a crossing?

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Reduction to opposite five-point classes

Consider a proper partial three-coloring of five-sets on
twelve points, under the
[two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Suppose there is one crossing
$$
      C=A+x,\qquad D=B+x,\qquad T=\{t_1,t_2,t_3\},
$$
where $A,B,\{x\},T$ partition the points, $C,D$ are active
and $A+t_i,B+t_i$ have color $i$. No other crossing,
inactive degree or general six-set coverage hypothesis is used.

**Unless the two exterior partitions have sizes $(5,1,1)$
and $(1,5,1)$ in the same color order, there are at least
90 misses.** The exceptional profile is given up to renaming
colors and reversing ends. This reduces the crossing problem
to one configuration in which the large color changes and
one color stays a singleton.

For each end, label one of the three colors exceptional
so that every partial list in its swap component has this
color. This is possible by the
[partial list theorem](Partial-Lists.md#one-color-for-all-partial-lists).
The exception can always be chosen to have exterior size
at least two. Indeed sizes are preserved by active swaps
and a singleton admits no partial list. If there are no
partial lists, use any color of size at least two.

Name the exceptional colors 1 at $C$ and $e$ at $D$, where
$e=1$ or $2$. Color 3 is then eligible at both ends. Use
$s,h$ for the sizes of the exceptional classes, and $a,b$
for the sizes of color 3 at $C,D$ respectively. Thus
$$
           1\le a,b\le4,\quad 2\le s\le6-a,\quad
           2\le h\le6-b.
$$
If $a=b\ge2$, use [one balanced color](One-Balanced-Color.md#the-theorem).
When $e=1$ the same applies to color 2 if its sizes
are equal and at least two.

## The singletons

Let $a=b=1$. Arrange $s\le h$ by interchanging ends
and, if $e=2$, interchanging colors 1 and 2 at the same
time. In the common case $e=1$, equality $s=h$ gives
[one balanced crossing](One-Crossing.md#only-the-two-incident-components)
since both eligible colors have equal sizes. This includes
the case where both are singletons. For $e=2$ the pair
$s=h=5$ is precisely the exception in the statement.

The [singleton generator](single_tip.py) tests the other
possibilities using the normalization below. In the
common case these are $2\le s<h\le5$. In the different
case these are $2\le s\le h\le5$ with $s<5$.

## Unequal sizes of color 3

Arrange $a<b$ by the same reversal. When $e=1$ write
$p=7-a-s$, $q=7-b-h$ for the sizes of color 2. If $p=q$,
either the balanced color argument or the singletons case
applies with colors 2 and 3 exchanged. Otherwise we may
assume the sorted pair $(p,q)$ is lexicographically at least
$(a,b)$ by exchanging the eligible colors and reversing ends
as needed. The [unequal generator](unequal_layers.py)
loops through precisely these ranges.

## Normalizing the rows

Use point masks $C=31$, $D=481$, $x=1$, and representatives
$512,1024,2048$ in color order. At $C$ the exterior class
of color 1 consists of its representative and the first
$s-1$ points of $D-x$. The color-3 class uses its
representative and the last $a-1$ points. Put the remaining
exterior points in color 2. At $D$ do likewise with
$C-x$ and sizes $h,b$, putting the first group in color $e$.

Split the five points of $C$ according to the statuses of
$B+z$ for $z\in C$. Write $Z_C,H_C$ for the active and
inactive points, and $R_{C,i}$ for the points giving color
$i$. Use analogous notation at $D$ with $A+w$. Set
$$
           u=|Z_C|,\quad w=|Z_D|,\quad
           r=|H_C|,\quad t=|H_D|.
$$
The points of $Z_C-x$ and $H_C$ are in the missed list
for deleting $x$ at $D$. It avoids the representatives, so
if nonempty it is partial of color $e$. The other points
of $C-x$ have their indicated extension color at $D$.
Consequently the first $h-1$ points can be sorted in order
$Z_C-x,H_C,R_{C,e}$. Similarly the first $s-1$ points
of $D-x$ sort in order $Z_D-x,H_D,R_{D,1}$.
This uses independent permutations within the exterior classes.
The ranges are exactly
$$
            u,w\ge1,\quad r,t\ge0,\quad
            u+r\le h,\qquad w+t\le s.
$$
In the singleton case with $s=h$ impose $(u,r)\le(w,t)$
lexicographically by reversal.

At $C$ the [three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
and the rainbow four-set lemma give the following requirements
for the list $M_z$ of all missed replacements on deleting $z$.

* In $Z_C$ the opposite site is active and all representative
  exchanges are colored as indicated. The list is empty
  or partial of color 1.
* In $R_{C,i}$ the opposite site has color $i$. The exchange
  to $t_i$ is active, so $M_z$ has color $i$.
* In $H_C$ the opposite site and the exchange to $t_e$ are
  inactive. Indeed the responsible exchange has the extension
  color of $z$ at $D$. Thus $M_z$ has color $e$.

Whenever a list has a color different from the exceptional
one it is full. All replacements outside the list take
their exterior color. Apply the same rules at $D$, exchanging
the roles of 1 and $e$.

For each eligible color shared by the two ends, a stronger
conclusion follows from the
[fixed-layer proof](One-Balanced-Color.md#the-fixed-layer).
For color 3 put $K=P_3(C)\cup P_3(D)$, of size $a+b-1$.
Every exchange in $K$ is active and every exchange from
outside $K$ into it is colored 3. Exchanges from inside
$K$ to a different color are colored as indicated, since
a deletion inside $K$ already has active replacements in
color 3. These facts apply for every distribution of $K$
with the prescribed sizes. This includes $a=b=1$, when
no points of $K$ are taken and every replacement to its
single point has color 3. The analogous facts at the
original roots apply to color 2 when $e=1$.

## Verification

Use the [general formula](aligned_triple.py) with the
inactive-degree parameter set to `None` and all clauses
requiring a six-set to be nonblank discarded. As in
[the opposite-class check](Layer-Opposite.md#class-sizes-three-and-two),
all its remaining clauses are necessary. Include the
active roots with their prescribed palettes and the
forced labels on every exterior pair of distinct classes.
The unequal-size tests impose these also for every distribution
in $K$. The row data at the original crossing are imposed
by a disjunction over $u,w,r,t$. Finally require at most
89 misses.

All tests are unsatisfiable. These are the numbers of
formulas and inferences verified by
[ordered RUP](square_rup.cpp) with CaDiCaL 2.1.2.

| Sizes of color 3 | Exceptional colors | Formulas | Inferences |
|---|---|---:|---:|
| $1,1$ | Same, $h<5$ | 3 | 20,812 |
| $1,1$ | Same, $h=5$ | 3 | 667,624 |
| $1,1$ | Different | 9 | 1,246,800 |
| Unequal | Same | 15 | 266,466 |
| Unequal | Different | 35 | 557,359 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B single_tip.py --checker /tmp/square_rup
leancap-run python3 -B unequal_layers.py --checker /tmp/square_rup
~~~

This proves the reduction. In particular it uses no
assumption on the partial colors of any other components.
