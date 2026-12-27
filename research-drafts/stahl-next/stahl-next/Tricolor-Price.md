# Charging tricolored six-sets only on transversal splits

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bounds

Partially color the five-sets of twelve points by three colors,
different on disjoint sites. Let $M$ be the misses, $G$ the
[active misses](Cone-Squares.md#active-misses-already-occur-in-private-components).
Assume each member of $G$ has a private four-face. There is
**no condition on six-sets**. Let $s$ count six-sets with all
three colors. At a miss $C$, let $r(C)$ count the points $i$
such that the complement of $C+i$ has all three colors.

Either a private component gives 90 misses, or for both
rows of the following table
$$
  21|M|+\sum_{C\in M\setminus G} L_{r(C)}
                         \ \ge\ \frac{693}{8}b_6 .                 \tag{1}
$$
Use the [matching cube minimum](Matching-Squares.md#an-exact-projection)
$b_6\ge28$ and divide the tabulated entries by the indicated
denominator to get $L_r$.

| Denominator | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 51 | 384 | 530 | 622 | 697 | 714 | 680 | 561 | 255 |
| 15 | 144 | 152 | 181 | 205 | 210 | 200 | 165 | 75 |

Every tricolored six-set has blank complement and all six
misses there are inactive, since at a private active miss the
extensions are nonblank. Hence $\sum r(C)=6s$. In particular,
using $51 L_r\le384+146r$ in the first row,
$$
         485|M|+292s-128|G|\ \ge\ 17\cdot693 b_6/8             \tag{2}
$$
in the absence of an odd private component. A tricolored six-set
therefore costs at most $292/485$ of a site, even when no two
of them have a common facet. This improves the cost of one or
two sites per split in the [deletion estimate](Virtual-Palettes.md#the-statements).
For example, with $b_6\ge30$ this would give 90 for $s\le3$.
With $b_6\ge32$ it would give 90 for $s\le13$, and the second
row would give 90 whenever $r(C)\le1$ without a limit on $s$.

## A weighted cube question

Here is one sufficient cube statement to prove **90 for all
these colorings**. Take the two matching cube tests and any set
$A$ of six-cube vertices such that

* $A$ contains no antipodal pair,
* each vertex of $A$ has all its six incident edges marked,
* each opposite vertex has at least one marked incident edge
  that does not meet $A$.

The question is whether the number $m$ of marked edges satisfies
$$
                       m\ge32+\tfrac65 |A| .                    \tag{3}
$$
In the marking below take for $A$ the blank transversals with
tricolored complements. A tricolored transversal has six
incident edges, the facets, and at least one of each color.
Those of one color are additionally marked, giving the third
condition since no colored site lies in a blank six-set.

For a fixed six-set the probability of being transversal is
$6!/11!!=16/231$. Thus (3) would permit replacing $L_r$ by
$L_r-6r/5$ in the second row of (1) with $b_6$ set to 32,
since $(693/8)\mathbb E|A|=6s$. The largest adjusted entry
is $151/15$, at $r=3$, and
$89(21+151/15)<2772$. This is the claimed sufficiency.
The star condition can also be combined with an adjacency
condition. If the right side in (3) is instead $32+a|A|+b e(A)$
where $e(A)$ counts cube edges within $A$, subtract
$a r+b\binom r2$ from each entry. Indeed each such pair of tips
at a miss is the omitted pair with probability $8/(33\cdot21)$.
For example $a=9/10$ and $b=3/10$ would suffice as well.

## One common color and the incidence bits

Suppose no odd private component. Use the
[incidence equations and erasure](Winding-Deletion.md#the-incidence-test),
choosing the incidence bits afresh on every matching. At a
six-set $H$ containing one or two colors choose bits on its
colored facets that agree for equal colors and differ for
distinct colors. They are the incidence bits at the points
omitted from $H$. This is compatible with the split equations,
since when the other side is nonblank the two-color side
faces a singleton palette. The bits on either side are
determined up to a common additive constant in that case.

Take a **single** uniformly random color $a$ for the entire
matching. At a tricolored transversal $H$, mark every facet
of color $a$. Choose bits distinguishing the other two colors.
At a tricolored six-set that is not a transversal, distinguish
the colors on the retained facets. There are at most two
such facets since any retained facet must delete a point of
an internal pair. No split equation constrains any of these
choices at tricolored six-sets. The private erasure continues
to apply since it only uses the original equations at splits
with two nonblank sides.

At $C\in M\setminus G$ put the label $b_{ij}$ on a pair of
exterior points $i,j$ if the other five exterior points are
colored, using that color. Let $L(i)$ be the incident label
set at $i$. This is the palette on $H_i=U\setminus(C+i)$.
Call $i$ special if $|L(i)|=3$, so their count is $r(C)$.

Suppose $C$ is retained, with omitted pair $ij$. Exactly
$H_i,H_j$ are transversals among these seven six-sets.
Compute a cost for $ij$ as follows.

1. At each special endpoint $i$ or $j$, ignore incident labels
   of color $a$. If $b_{ij}$ was ignored, charge **one**,
   even when both ends ignored it.
2. Let $u_i$ on the remaining labels at $i$ distinguish them
   by a bit. Choose $u_j$ likewise. Include the direct entry
   $u_i(b_{ij})+u_j(b_{ij})$ if the label remains.
3. For each $q$ with both $b_{iq},b_{jq}$ remaining, include
   $u_i(b_{iq})+u_j(b_{jq})+[b_{iq}\ne b_{jq}]$.
   Add the smaller of the two bit counts in the list to the
   charge. Use zero for the empty list.

To see this, start with the [matching winding proof](Matching-Winding.md#repair-at-an-omitted-pair).
Ignored labels are already marked. Each additional colored
mark at a transversal is opposite a unique retained miss at
the complementary blank transversal. Thus step 1 accounts
for **all** such marks. The lists in steps 2 and 3 agree
with the incidence lists up to a constant on the entire
list, since the two retained facets at the intermediate
$H_q$ have bits differing precisely when the two labels
differ. The bits $u_i,u_j$ need only agree with the chosen
incidences up to constants. There may be further marks
allowing more omissions from a list, which we do not use.
The majority construction pays for every remaining pair
and square requirement.

## Averaging and the row calculation

Let $w(C)$ be the sum over 21 pairs of the expected charge,
averaging over $a$. A fixed miss is retained with probability
$8/33$ and each omitted pair is equally likely. Thus (1)
holds with $w(C)$ in place of $L_{r(C)}$.

Use the [row transfer](Winding-Rows.md#seven-disjoint-partners).
Count $p$ on blank pairs with distinct doubletons $L(i),L(j)$.
For $z$ count distinct singleton pairs after giving a virtual
singleton to every empty $L(i)$. If the other side of this
empty split has two colors, give it the unique complementary
label. If it has one color, avoid it. Otherwise give any
singleton. This preserves the
injection from $p$ to $z$. At the opposite miss the two
palettes are singleton complements or empty on sides facing
the two original doubletons. That miss is inactive by private
comparison. Thus the total cannot decrease on replacing $w$
by $w+t(z-p)$ for any $t\ge0$.

For $r=0$ use the [regular rows](Virtual-Palettes.md#transfer-with-empty-label-sets).
The positive row tables there and in
[Winding-Rows](Winding-Rows.md#rows-of-positive-price) give
the asserted bounds for $t=8/17$ and $t=3/5$ respectively,
and at zero price $z\le16$. For $r>0$ the
[finite calculation](tricolor_price.cpp) gives these maxima.

| $r$ | Rows | $3w$ | $51w+24(z-p)$ | $15w+9(z-p)$ |
|---:|---:|---:|---:|---:|
| 1 | 3,588,422 | 34 | 530 | 152 |
| 2 | 6,233,196 | 38 | 622 | 181 |
| 3 | 4,311,790 | 41 | 697 | 205 |
| 4 | 2,205,554 | 42 | 714 | 210 |
| 5 | 544,859 | 40 | 680 | 200 |
| 6 | 59,587 | 33 | 561 | 165 |
| 7 | 99 | 15 | 255 | 75 |

Generate all blank or three-color edge labelings without a
rainbow triangle. Add a last vertex of minimum final labeled
degree, which is possible in every graph. Through six vertices
retain one representative up to vertex and color permutations,
by sorting the incident count vectors and trying all ties and
all color orders. This gives $2,6,48,902,56280$ representatives
at orders two through six. At seven vertices keep repetitions.
For $z$ assign isolated vertices successively to a smallest
singleton group. This maximizes the number of pairs across groups,
since each placement adds the group's current size to the sum
of within-group pair counts. These possible increments form
three increasing lists. The computation then uses the stated
bit tests on the neighborhood masks.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -march=native tricolor_price.cpp -o /tmp/tricolor_price
leancap-run /tmp/tricolor_price
~~~
