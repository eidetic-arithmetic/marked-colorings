# A layer forces 49 losses and every saving costs at least 48

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

On the five-sets of twelve points take demand $1+e(S)$ with
arbitrary nonnegative integer point weights totaling $W$. For
$W+3$ intersecting families let $D$ be the multiset of positive
deficits, one copy per unit of missing demand. Then
$$
                            |D|\ge48.
$$
If one perfect matching retains exactly ten losses the lower
bound is **49**. A matching retains a site if that site
contains none of its edges.

We use only the [matching bound and its equality case](Matching-46.md#the-two-bounds).
Thus the theorem applies to abstract multisets whenever each
matching retains at least ten and at ten the sites form the
specified layer. We separate the two alternatives. In the second
one we also obtain an abstract covering bound for elevenfold
covers, with no assumption about colors or layers.

## Three averages around a layer

Suppose $M$ retains ten. Label its pairs $(i,i+5)$ for
$0\le i<5$, together with $(10,11)$. Label within the first
five pairs so that the ten sites choose two points in $[0,4]$
and three in $[5,9]$, one point per pair. Let $G$ permute these
five pairs preserving the order in each and freely exchange the
two spare points. Consider the matchings
$$
\begin{aligned}
 A&=(0,1)(2,8)(3,7)(4,10)(5,9)(6,11),\\
 B&=(0,5)(1,6)(2,8)(3,7)(4,10)(9,11),\\
 C&=(0,5)(1,6)(2,8)(3,9)(4,7)(10,11).
\end{aligned}
$$
Of the ten layer sites, $A$ retains two omitting different pairs,
$(5,9)$ and $(6,11)$. Matching $B$ retains four with both $(4,10)$
and $(9,11)$ occurring as omissions. Each of these matchings
therefore retains **at least eleven**, since equality at ten
requires a common omitted pair. Matching $C$ retains one layer
site and at least ten sites in all. This holds throughout each
$G$-orbit.

For every site $S$ discarded by $M$, let $p_X(S)$ be the
probability that a uniform $G$-translate of $X$ retains it. Then
$$
                6p_A(S)+3p_B(S)+2p_C(S)=12/5.                 \tag{1}
$$
Here is the whole count. The number $c$ of contained pairs of $M$,
$a=|S\cap[0,4]|$ and $z=|S\cap\{10,11\}|$ determine its orbit.
Indeed they specify the numbers of full, empty and each type of
single pair on the first five pairs. The columns after orbit size
count sites retained by the indicated matching. Each entry is
obtained by taking five points from five distinct pairs of that
matching and tallying $(c,a,z)$, omitting $c=0$. The [short replay](matching48.py)
checks (1) on all 600 sites.

| $c$ | $a$ | $z$ | Size | $A$ | $B$ | $C$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 2 | 10 | 2 | 4 | 0 |
| 1 | 1 | 0 | 20 | 4 | 6 | 3 |
| 1 | 1 | 1 | 60 | 14 | 8 | 18 |
| 1 | 1 | 2 | 30 | 8 | 8 | 0 |
| 1 | 2 | 0 | 60 | 14 | 14 | 9 |
| 1 | 2 | 1 | 120 | 28 | 16 | 36 |
| 1 | 2 | 2 | 30 | 8 | 8 | 0 |
| 1 | 3 | 0 | 60 | 14 | 14 | 9 |
| 1 | 3 | 1 | 60 | 14 | 8 | 18 |
| 1 | 3 | 2 | 10 | 2 | 4 | 0 |
| 1 | 4 | 0 | 20 | 4 | 6 | 3 |
| 2 | 1 | 2 | 20 | 6 | 4 | 0 |
| 2 | 2 | 0 | 30 | 10 | 4 | 0 |
| 2 | 2 | 1 | 20 | 8 | 0 | 0 |
| 2 | 2 | 2 | 20 | 6 | 4 | 0 |
| 2 | 3 | 0 | 30 | 10 | 4 | 0 |

Sum (1) over the other losses, with multiplicity. The result is
$$
              \tfrac{12}5(|D|-10)
              \ \ge\ 6(11-2)+3(11-4)+2(10-1)=93.
$$
Thus $|D|\ge 10+155/4$, proving the conditional bound.

## An elevenfold cover needs 48 sites

Suppose every perfect matching retains at least eleven. Write
$L=|D|$. We adapt the [two conditional counts](Matching-44.md#the-first-edge).
With three prescribed edges, the sum retained over their fifteen
completions is a multiple of six. Indeed each surviving site still
has at least two points to match on the six remaining points, and
the counts for two, three or more are respectively twelve, six
and zero. The sum is therefore at least $168$, so the mean after
fixing any two or fewer edges is at least $56/5$.

Fix $ij$ and let $d_i,c_{ij}$ denote the point and pair degrees.
Put
$$
 T_{ij}=L+2(d_i+d_j)-5c_{ij}.
$$
With $ij$ fixed the mean is $8T_{ij}/63$, so $T_{ij}\ge89$.
Moreover $\sum_{j\ne i}T_{ij}=21L$, giving $L\ge47$.
Suppose $L=47$. The nonnegative slacks $T_{ij}-89$ sum to
eight in every row and are congruent to $x_i+x_j$ modulo five
where $x_i=2d_i-1$.

For any two points the ten common columns have combined budget
at most sixteen. If their $x$ values have cyclic distance two
modulo five, each such column costs at least two, impossible.
There are at most two values, consecutive if distinct. A single
value forces the common residue of all slacks to vanish, since
the row length is eleven. This contradicts the row sum eight.
For two values $x,x+1$ the cross residue must vanish, since
otherwise one of the two groups has every residue positive
in its rows. The within-group residues are then four and one,
so the sizes are at most three and nine. Both bounds are
equalities. Every slack is minimal, giving the following table.

| Group | Size | $d_i\bmod5$ | $T$ within | $T$ across |
|---|---:|---:|---:|---:|
| $P$ | 9 | 2 | 90 | 89 |
| $Q$ | 3 | 4 | 93 | 89 |

## The last two rows

Fix $i\in P,j\in Q$. For an additional edge $kl$ let $m_a$ count
sites containing neither edge and meeting their union in $a$
points. As in the [eight-point count](Matching-44.md#a-cancellation-on-eight-points)
the mean on completions is $4B_{kl}/35$ with
$B_{kl}=2m_1+5m_2$, hence $B_{kl}\ge98$. A uniform partner of
any fixed $k$ restores the first-edge mean. Each row now has
slack
$$
                   \sum_{l\ne k}(B_{kl}-98)=10\cdot89-9\cdot98=8
$$
on the remaining ten points. By the [second congruence](Matching-44.md#two-nested-congruences)
$$
 B_{kl}\equiv u_k+u_l\pmod4,\qquad
 u_k=d_i+d_j-2c_{ij}+2d_k+c_{ik}+c_{jk}.
$$
From the formula for $T$, the pair degrees within $P$, across
and within $Q$ have parities odd, even and even respectively.
Consequently the eight remaining $P$ points have one parity of
$u$ and the two remaining $Q$ points the other.

Each $Q$ row spends its entire eight on the eight odd cross
slacks. Thus all cross entries are 99 and the $Q$ pair has
entry 98. The two $Q$ residues of $u$ coincide modulo four
by the cross entries, so they are odd by the $Q$ pair. All
eight $P$ residues coincide and are even. Within $P$ each
slack is therefore two modulo four, costing at least fourteen
per row. This contradiction finishes the proof.
