# Distinct extensions in a reversible system

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The sharp bound on eleven points

On eleven points let $\mathcal R$ be a nonempty family of four-sets.
Partition the seven points outside each $A\in\mathcal R$ into three
named parts $P_i(A)$ of sizes $3,2,2$ in **any** order, possibly
different at every member. Require reversibility. For every
$t_i\in P_i(A)$ the complement $B$ of $A\cup\{t_1,t_2,t_3\}$
belongs to $\mathcal R$ and $t_i\in P_i(B)$ for each $i$.

**For each fixed name $i$, at least 90 distinct five-sets occur
as $A+t$ with $A\in\mathcal R$ and $t\in P_i(A)$. Equality for
one name forces the full product on blocks of sizes $5,3,3$.**
In that product take $2,1,1$ points respectively and use the
respective blocks for the exterior labels. Each name gives exactly
90 five-sets. No coloring of the five-sets, consistency of their
labels, connectivity or interlacing assumption is required.

### Counting repeats

Distinguish name 1 and write $m=|\mathcal R|$, $a_A=|P_1(A)|$,
$I=\sum_A a_A$. Let $J$ count ordered pairs $A,X$ of members
with $|A\cap X|=3$ and the point of $X\setminus A$ in $P_1(A)$.
We prove the stronger inequality
$$
             4\big(I^2-90(I+J)\big)\ \ge\ m(m-90).                \tag{1}
$$
If $k_F$ counts representations of a five-set $F$ by the
distinguished name, then
$$
           \sum_F k_F=I,\qquad \sum_F k_F^2\le I+J.
$$
Every ordered pair of different representations is counted by $J$,
since their union is $F$. The definition of $J$ needs the
label at only the first member.

By the [vertex theorem](Rainbow-Fans.md#a-product-bound-for-reversible-choices)
we have $m\ge90$, with equality only in the stated product. It
applies because all the profiles have the same squared norm and
each coordinate differs by at most one. Cauchy–Schwarz now gives
$$
              |\{F:k_F>0\}|\ \ge\ \frac{I^2}{I+J}\ \ge\ 90,
$$
strictly if $m>90$. In the product, the number of choices in a
block of size $2b+1$ stays the same when taking $b+1$ points
in place of $b$. This proves both directions of the equality claim.

### Verification by reversing transitions

For an ordered pair $A,X$ form the $4\times4$ intersection matrix
$M$ of their partitions, in the order member, part 1, part 2, part 3.
Rows refer to $A$, columns to $X$, with indices starting at zero.
Write $n=(4,s_1,s_2,s_3)$ for row sums, $r$ for column zero, $a=n_1$
and $b$ for the sum of column one. Put $d=[r_0=4]$ and
$e=[r_0=3,\ r_1=1]$. The contribution of this pair to the
left side of (1) minus the right side is
$$
                 S(M)=4(ab-90(ad+e))-1+90d .
$$

Use [the transition charge](Rainbow-Fans.md#charging-the-transitions)
with reference $A$. A transversal at $X$ selecting representatives
in reference groups $t=(t_1,t_2,t_3)$ has multiplicity
$\prod_{i=1}^3 M_{t_i i}$. Its opposite member has shape
$v_j=n_j-r_j-\#\{i:t_i=j\}$. For each row $s,r,v,t,w$ of the
[coefficient table](distinct_extensions.txt) charge $w$ for
each such choice, and $-w$ with $r,v$ interchanged. All other
charges are zero. The total $L(M)$ of these charges sums to zero
over $X$ for fixed $A$. Reversing a transition preserves the
representatives and their labels.

Sum $10^{11} S(M)-L(M)$ over four matrices, taking both orientations
and independently allowing the simultaneous interchange of names
2 and 3 on both axes. The [integer checker](distinct_extensions.py)
finds a minimum of **$-16$** over 6,573 matrices. It uses every
matrix with the prescribed row and column profiles, requiring a
diagonal matrix when the members coincide. Run

~~~sh
python3 -B distinct_extensions.py
python3 -B rainbow_fans.py
~~~

The first check requires only the 324 nonzero coefficients for
$r<v$ found by linear programming. The second replays the vertex
theorem. Summed over ordered pairs, each of the four orientations
has the same score sum and zero charge sum. Since
$16\binom{11}4^2<4\cdot10^{11}$, the integer difference in (1)
is greater than $-1$. This proves (1).

## A singleton in only one color

Consider a connected [reversible system on $3c$ points](Paired-Rainbows.md#a-product-theorem-in-arbitrary-dimension)
with $c$-set members, $c\ge2$ nonempty exterior parts, and a
consistent proper coloring of all extensions. Suppose there is a
name $d$ such that **only $d$ may have a part of size one**.

Either all parts have size two throughout, or $P_d$ is the same
singleton everywhere. In the latter case deleting that point
and name gives a reversible system on $3c-1$ points with $c-1$
parts, one of size three and the rest of size two.

The profiles have only these two possibilities by their sum.
At a balanced member $B$, the points outside $B$ split into
two complementary transversals $A,T$. Both are neighbors of
$B$, and every neighbor arises this way. At $A$ the set $T$
is a transversal. Similarly $A$ is a transversal at $T$.
If $A$ has a part of size three with name $j$, then $j\ne d$
and two points of $B$ have name $j$ at $A$. At least one
point of $B$ has name $j$ at $T$, since $j$ cannot be a
singleton there. We can choose different such points, giving
disjoint extensions of $A,T$ with the same color. This contradiction
shows that all neighbors of $B$ are balanced.

Connectedness gives the first alternative if any member is
balanced. Otherwise the singleton of name $d$ is a representative
on every transition and so is unchanged along it. Deleting this
fixed exterior point preserves the rule in both directions.

## Consequence for ninety misses

In a partial proper three-coloring of the five-sets of twelve
points with pairwise intersecting misses, give all misses color
4. Take the [rainbow components](Separated-Four.md#the-test) of
the resulting full coloring. **If in any one component at most
one color ever occurs as a singleton part, at least 90 sites
are missed.** Blank six-sets are permitted. The component may
have either interlacing parity.

The balanced case is [already sharp](Paired-Rainbows.md#the-sharp-ninety-for-a-balanced-component).
Otherwise delete the fixed singleton as above. If its name is 4,
each of the at least 90 members downstairs gives a different
miss by restoring the point. If it is an ordinary name, the
[distinct extension theorem](#the-sharp-bound-on-eleven-points)
applied to name 4 gives 90 different misses directly.

In the unbalanced case equality forces the product on the other
eleven points. When the singleton is 4 the misses consist of the
fixed point and the $2,1,1$ selections. Otherwise they consist of
the same selections with one extra point in the block of name 4
and omit the fixed point. This lists every miss because the
displayed families already have size 90.

Thus a coloring with intersecting misses improving on 90 must
exhibit **at least two different singleton colors in every
rainbow component**.
