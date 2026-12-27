# Three middle pairs in the first column

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [eleven-point profile](Five-Lift-Direct.md#theorem), with
any number of outside points and arbitrary nonnegative integral
weights. **A point of weight one in $X$ is impossible.** Together
with the unmarked case, this excludes the profile whenever the
least of the four weights is at most one.

The proof has two parts. An order on the first column can isolate
one of three pairs of names. Keeping the same active lists for
all three orders reduces 5,525 partitions to 44. The
[four-set cover argument](Five-Lift-Cover.md) excludes these
last partitions using the actual locations of the active four-sets.

## Choosing the middle pair

Let $1\in X$ have weight one. In the [comparison construction](Five-Lift-Faces.md#the-comparison-signs)
keep the $3+e(X)$ names of $K$ and trim the lists at active sites
once, before doing any comparisons. For an active four-set $S$
let $V_i(S)$ be the retained $1+e_i$ names at $S+i$. At an active
pair $F$, let $L(F)$ be the **three** names left in $K$ after
removing the retained names at $F\cup(X-1)$. Thus
$$
               S\cap F=\varnothing\implies V_1(S)\subseteq L(F).
$$
For an active triple $D$, columns $1,j$ together use at most
$3+e_j$ names over all active four-sets avoiding $D$, by the
site $D\cup(X\setminus\{1,j\})$.

Fix any total order on the vectors, comparing first columns first.
Identical vectors at disjoint four-sets would have pairwise disjoint
columns, requiring $4+e(X)$ names. Give $\alpha$ to the winning
vector as in the construction. Use [direct activity](Five-Lift-Direct.md#applying-the-comparisons)
throughout. In particular, along a path between opposite
comparisons the side kept fixed contains an active triple.

At a source of $\beta$, let $S$ be the fixed four-set and $U,U'$
the varying four-sets in two opposite comparisons. The first
columns of $U,U'$ differ. Indeed if equal they must also be
$V_1(S)$, or the winner is unchanged. Then the entries of $U,U'$
in column $j\ne1$ both avoid that first pair and are equal by the
two-column bound at an active triple in $S$. This applies to every
$j$, ruling out variation. Thus on every pair $F$ of the fixed
side of the face we have
$$
        L(F)=V_1(U)\cup V_1(U'),\qquad
        V_j(S)\cap L(F)=\varnothing\quad(j\ne1).
$$
Both varying entries in column $j$ meet $L(F)$, since avoiding it
would require $3+(1+e_j)$ names at the same two-column test.

At a source of $\gamma$ the two sides have sizes three and two.
Each has a constant list on its pairs, by the $\beta$ sign toward
that side. These two lists differ. To see this let $D$ be the
triple. The variation with fixed side $D$ exhausts its list on
first columns of four-sets avoiding $D$. The fixed four-set in
the variation toward the pair also avoids $D$, with later entries
avoiding the pair's list. Equality of the lists contradicts the
two-column bound at $D$. Moreover the ordered lists are determined
on each size-four subface, exactly as in the [triple and singleton
argument](Five-Lift-Faces.md#the-comparison-signs). The side
of size two extends to a triple on all of whose pairs the same
list occurs, disjoint from the original triple. Every active
four-set through the original triple avoids a pair of the new
one, and the variation toward the new one exhausts its list.

Now choose a triple $H$ of names to favor. Put all three pairs
of $H$ ahead of all other first columns, in the order
$$
                           P>W>Q .
$$
For a tie at $P$, prefer the second column **avoiding** the
name in $H\setminus P$. For a tie at $Q$, prefer one **using**
the name in $H\setminus Q$. Complete the order arbitrarily
subject to comparing first columns first.

**At any $\gamma$ source involving $H$ and $J$, we must have
$H\cap J=W$.** Use the variation toward $H$. Both varying first
columns are pairs of $H$. The fixed first pair lies in $J$,
since the fixed four-set avoids the other side. Outside the
three preferred pairs it always loses. At $P$ it always wins,
even on a tie. Indeed the fixed second column avoids $H$ while
the varying second columns meet $H$ and avoid the fixed first
pair by disjointness. At $Q$ the same argument makes it always
lose. Hence it is $W$. Since $H\ne J$, the intersection is
exactly $W$.

This argument works for **each** of the three choices of $W$.
The lists do not change, although the comparison signs and chains
can change completely.

## Three disjoint sets of comparisons

Use the [row cones and odd parity](Five-Lift-Faces.md#row-cones-and-private-pairs)
for every tournament on the distinct lists, giving the winner
the sign of $\gamma$. Use the fixed order $R_1,R_2,R_3$ on rows,
where the first two meet at $d$ and $C=R_3$ has four private points.
The [ordered-list projection](Five-Lift-Parity.md#keeping-the-ordered-lists)
and [vanishing on the first two rows](Five-Lift-Parity.md#two-rows-vanish)
apply without a change. They require only uniqueness of the
ordered lists at size four, row permissions and freedom to reverse
one final comparison.

Record the lists on **all ten pairs** in $C+d$, giving every
inactive pair its own fresh symbol. Write $h$ for the block of
pairs with list $H$, and similarly $j$ for $J$. For any unrecorded
list use the empty block. Dummy symbols can be allowed in the
upper bounds since every pair at a contributing source is active.

Let $V(h,j)$ be spanned over $\mathbb F_2$ by the following
arrays on the twelve directed pairs in $C$.

* Take $E_{xy}$ if $xd\in h$ and $x\ne y$.
* Take $E_{xy}+E_{xz}$ if $yz\in j$ and $x\notin\{y,z\}$.

The contribution from an ordered comparison $H,J$ belongs to
$$
  U(h,j)=\{b\in V(h,j)\cap V(j,h)^{\mathsf T}:
                          \ \sum_{x\ne y} b_{xy}=0\}.
$$
Indeed [reading both row signs positive](Five-Lift-Parity.md#twelve-directed-entries)
gives the first generators from $(xd,y)$ and the second from
$(x,yz)$. Sign reversal gives the transpose condition, and
flipping one comparison gives even weight. We have used no
restriction on which pairs are exceptional.

Project each array to
$$
                    \left(b+b^{\mathsf T},\ \sum_{x<y} b_{xy}\right).
$$
Transposing does not affect this projection on an even array.
Call a collection of comparisons sufficient if the sum of the
projected spaces contains $(0,1)$. Odd parity requires sufficiency.
Comparisons between two unrecorded lists contribute zero, and
all unrecorded lists against a given block may be combined by
linearity.

Fix $h$. Allow all comparisons not using $h$, together with
that of $h$ against the empty block. Unless these already suffice,
there must be **three pairwise disjoint groups** of other blocks,
each sufficient when its comparisons with $h$ are added to the
allowed ones. Indeed choose each middle pair $W$ in turn. A
recorded neighbor $J$ can participate only for $W=H\cap J$.
An inactive dummy could never be required to contribute.

## Replay

Run `leancap-run python3 -B five_lift_marked.py`. The
[checker](five_lift_marked.py) partitions the ten pairs in
lexicographic order on $0,1,2,3,4$, where $4=d$. Append the
next pair to a block or start a new block. The 115,975 partitions
give 5,525 representatives under permutations fixing $d$. For
each, use the [list calculation](five_lift_parity.py) to form
$U(h,j)$, treating every pair of $C$ as eligible. Test span
membership by binary elimination. To find three disjoint groups
it suffices to use inclusion-minimal sufficient additions, each
leaving at least two other neighbors available.

| Condition | Representatives |
|---|---:|
| Initial | 5,525 |
| Sufficient with all comparisons | 3,802 |
| Pass the three-group test at every block | 44 |

Among the last 44 there are $1,13,19,9,2$ with one through
five blocks, respectively. We finish by [eliminating covers
of the recorded pairs](Five-Lift-Cover.md#choosing-a-comparison-for-each-active-four-set).
