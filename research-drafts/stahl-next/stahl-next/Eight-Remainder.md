# What can remain on the last eight points?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The elevenfold covering theorem

If every perfect matching on twelve points retains at least
eleven members of a multiset of five-sets, then **the multiset
has size at least 49**, counting multiplicity. A matching
retains a set if the set contains no pair of the matching.

The theorem uses no coloring or layer assumptions. For
deficits of $W+3$ intersecting families with arbitrary point
weights there is now a stronger [bound of 52](Eleven-Deficits.md#the-bounds),
using the layer forced even at eleven. Here the argument has
to allow arbitrary configurations at eleven.

We prove the multiset statement. We can pad any smaller example
to size 48. We first deduce conditions valid at any size.

## The local excess

Take a multiset $D$ of five-sets on twelve points. Suppose
at least eleven occurrences survive every perfect matching,
where survival means containing none of the matching edges.
Fix two disjoint edges, discard the sites containing either and
count the remaining sites meeting their union in $i$ points
by $m_i$. Put $B=2m_1+5m_2$.

On the 105 perfect matchings of the remaining eight points let
$x(M)$ be the total surviving count minus eleven. It is a
nonnegative integer. The [two-edge count](Matching-44.md#a-cancellation-on-eight-points)
gives
$$
                       J=\sum_M x(M)=12B-1155.                 \tag{1}
$$
Write $h_e$ for the sum over matchings through edge $e$,
and $g_{ef}$ for the sum through two disjoint edges $e,f$.
After fixing $e$ the remaining six points have fifteen
matchings. A site can survive on these only if its remaining
part has two or three points, surviving twelve or six times
respectively. Thus
$$
            h_e=3+6z_e,\qquad z_e\in\mathbb Z_{\ge0},
            \qquad\sum_{e\ni i}z_e=(J-21)/6=2(B-98).          \tag{2}
$$
In particular $B\ge98$.

## When a third edge leaves just three units

If $z_e=0$ there is a pair $p_e$ on the remaining six points
such that the excess is one on the three matchings through
$p_e$ and zero otherwise.

Indeed on six points the function $x$ is in the linear
span of the edge indicators and the constant. For each
contributing site subtract the indicators of its internal
pairs from one, as at most one such pair can occur. Every
function $v$ in this span satisfies
$$
       \sum_{a\in P}\sum_{Q\ni a}v(Q)
            =4v(P)+\tfrac13\sum_Q v(Q)
$$
on each six-point matching $P$. Check an edge indicator.
If the edge belongs to $P$ the three inner sums are $3,1,1$.
Otherwise just one inner sum is one and the others vanish.
Distinct matchings share at most one pair. For a positive
entry with total sum three the identity therefore gives
$4v(P)+1\le 3v(P)+3-v(P)$, hence $v(P)=1$ and the other
two positive matchings both meet it in a pair. The three
pairwise meetings must use a common pair. Indeed two matchings
through $p$ differ by the pairing on the other four points.
A third matching cannot use one pair from each of those two
different pairings on four points, since they would intersect.

Consequently whenever $z_e=0$, for $f$ disjoint from $e$,
$$
       g_{ef}=\begin{cases}
          3& f=p_e,\\
          0& |f\cap p_e|=1,\\
          1& f\cap p_e=\varnothing.
       \end{cases}                                             \tag{3}
$$

## Comparing three splittings

For every four-set $U$ in the eight points, the number
$$
             C_U=g_{ef}-z_e-z_f,\qquad U=e\cup f,              \tag{4}
$$
is independent of the splitting into pairs, and
$C_U=C_{U^c}$ within these eight points.

To prove independence, it suffices by (2) to check that
$6g_{ef}-h_e-h_f$ is independent of the splitting.
On eight points $x$ is in the span of constants, edge
indicators and indicators of pairing a four-set internally.
Indeed avoiding all pairs internal to a site uses
inclusion-exclusion through two pairs. For a residual
four-set the sum of the two-pair terms is just its internal
pairing indicator.

* Constants work immediately. For the indicator of one
  edge $a$, the only dependence on the splitting occurs for
  $a\subset U$. Choosing $a$ instead of a splitting crossing
  it adds three to $g$ and $15+3$ to the sum of the two $h$'s.
* For the indicator of pairing $V$ internally, $h_e$ is three
  on edges entirely on one side of $V,V^c$ and zero across.
  The only dependence of either quantity on the splitting is
  when $|U\cap V|=2$. Pairing each side separately gives one
  for $g$ and six for the sum of the $h$'s. The other two
  splittings give zero for both.

Summing $g_{ef}$ over the three splittings counts the excess
through matchings pairing $U$ internally, the same total as
for $U^c$. Also $\sum_{e\subset U} z_e=\sum_{e\subset U^c} z_e$
by regularity in (2). This proves the complement identity.

The six-point identity also applies without the assumption
$z_e=0$. On $M=\{e,f,g,h\}$ it gives
$g_{ef}+g_{eg}+g_{eh}=4x(M)+h_e/3$. Substituting (2) and
(4) yields
$$
 4x(M)=z_e+z_f+z_g+z_h+C_{e\cup f}+C_{e\cup g}+C_{e\cup h}-1.  \tag{5}
$$
Also for each point $i$ outside $e$,
$\sum_{f\ni i,\ f\cap e=\varnothing}g_{ef}=h_e$.

## The eight-point check

The [first checker](eight_remainder.cpp) proves the following
two statements.

1. $B=98$ is impossible. Thus $B\ge99$ everywhere.
2. If $B=100$, then every $z_e\le2$. If in addition
   $C_U\le3$ for every $U$, then $x\le2$ and the pair
   $(\#\{e:z_e=2\},\#\{M:x(M)=2\})$ is one of
   $(0,6),(1,4),(3,0)$.

The argument allows $B=99$. We will need the classification
in the second statement only after forcing $B=100$ around a
particular first edge.

Regard the $z_e$ as the weights on a loopless graph on eight
points. In the two cases tested its common weighted degree is
zero or four. Fill rows in order, assigning weights to later
neighbors up to the remaining degrees at both ends. Within
consecutive later columns tied on all earlier rows, sort the
weights in nonincreasing order. Such permutations preserve
every earlier row and give a representative for every possibility.

For each edge with weight zero try every allowed $p_e$ in (3).
It fixes $C_{e\cup f}$ for every disjoint $f$ and also the
complementary entries. Discard choices violating the lower bound
$C_U\ge -z_a-z_b$ for any splitting of either side into $a,b$.
Merge the remaining choices, requiring agreement on overlaps.
In the row sums of $g$ following (5), substitute (4). When all
terms but one are known, fill in that one. The five entries in
each row refer to distinct complementary pairs of four-sets.
Use $-8\le C\le27$ since $0\le g_{ef}\le h_e\le27$.
Check the known row sums and iterate. The program asserts that
no entries remain unknown on reaching the next step.

Recover the 105 values by (5), requiring nonnegative integers
at most 27 and the correct edge sums. Check the conclusions
above, in the order given. The counts include possible repeats
under relabeling.

| Degree | Graphs | Each zero edge has a choice | Completed tables |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 |
| 4 | 2,664 | 30 | 21 |

After the additional test $C\le3$ the three types have counts
$3,8,2$ in the order shown.

## Finding a first edge

Now take $L=48$. Let $d_i,c_{ij}$ count occurrences containing
point $i$ and pair $ij$. Put $T_{ij}=L+2(d_i+d_j)-5c_{ij}$.
By [the conditional means](Matching-52.md#two-conditional-means)
$$
      \sum_{j\ne i} T_{ij}=21L,\qquad
      \sum_{l\notin\{i,j,k\}} B_{ij,kl}=10T_{ij}.
$$
In particular $T_{ij}\ge90$ by the new bound $B\ge99$.
We will find a first edge $ij$ with $T_{ij}=90$ and
**every** $B_{ij,kl}=100$.

Use the [second checker](matching49.cpp). Sort the twelve
degrees modulo ten, with sum $5L$ modulo ten. Start $T_{ij}$
at the least value at least 90 congruent to $L+2(d_i+d_j)$
modulo five. The row sums leave 344 residue lists. Generate
the increments in units of five by the same row procedure
as for $z$, sorting only within classes also tied on degree
residue. This determines $c_{ij}$ modulo four.

Once the two rows of $i,j$ are filled, use
[the congruence](Matching-44.md#two-nested-congruences)
$$
 B_{ij,kl}\equiv u_k+u_l\pmod4,\qquad
 u_k=d_i+d_j-2c_{ij}+2d_k+c_{ik}+c_{jk}.
$$
Lifting one degree by ten preserves these pair sums modulo
four. If the row budget $10T_{ij}-9\cdot99$ for $B-99$ is
below 27, subtract the nine least nonnegative residues from
each row budget. The remainders divided by four must be
nonnegative integers with even total and no entry exceeding
half the total, since they are degrees of a loopless multigraph.
Skip this test for larger budgets.

Four tables remain at this point. For each four-set $S$ the
[common value](Matching-52.md#a-common-quantity-on-four-points)
$D_S=B_{ij,kl}-T_{ij}-T_{kl}$ is at least
$99-\min(T_{ij}+T_{kl})$ over its three splittings and is
congruent to $\sum_{P\subset S,\ |P|=2}c_P-2L$ modulo four.
Use the least such value in place of each term on the left in
$$
       \sum_{S\supset\{i,j,k\}}D_S=T_{ij}+T_{ik}+T_{jk}-21L.
$$
Reject if this lower bound exceeds the right side at any
triple. The largest minimum slack is zero. For each table
passing this test the checker finds $ij$ with $T_{ij}=90$
and all $u_k+u_l$ divisible by four. Then the nine entries
of each row of $B$ are at least 100 and sum to 900. This
proves the assertion.

## Compatibility on ten points

Fix the first edge just found. Now write $x$ on the matchings
of the ten remaining points, still subtracting eleven. Use
$h_r,h_{re},h_{ref}$ for its sums through one, two or three
prescribed disjoint edges. For every $r$, (1) gives
$h_r=45$, so $\sum x=9\cdot45=405$.

The quantity $8h_{re}-h_r-h_e$ depends only on $U=r\cup e$.
Again check the indicator span from (4). Even a five-set
contributes only up to two internal pairs in inclusion-exclusion.
For an edge within $U$, choosing it adds fifteen to $h_{re}$
and $105+15$ to $h_r+h_e$, with other positions independent
of the splitting. For a four-set paired internally the only
variation is at intersection size two with $U$. Pairing
separately within and outside the four-set adds three to
$h_{re}$ and $15+9$ to $h_r+h_e$.

By (2) and constancy of $h_r$, write
$$
             h_{re}=3+6z_{r\cup e},\qquad 0\le z_U\le2.
$$
The upper bound uses the eight-point check **before** imposing
any extra upper bound on $C$. Write $z_{re}=z_{r\cup e}$.
Summing over seven possible partners of a third point outside
$r$ shows that the sum of $z_U$ through each triple is four.
Double counting gives sixteen through each pair, 48 through
each point and 120 in all. For a six-set $V$,
inclusion-exclusion on its complement gives
$$
      \sum_{U\subset V,\ |U|=4} z_U
          =120-4\cdot48+6\cdot16-4\cdot4+z_{V^c}=8+z_{V^c}.
$$

For a pairing $r,e,f$ of $V$, the quantity
$$
         h_{ref}-z_{re}-z_{rf}-z_{ef}
              =C^r_{e\cup f}-z_{ef}
$$
is independent of the pairing. Here $C^r$ denotes the table
after fixing $r$. The right side is unchanged by re-pairing
$e,f$ by (4). The same argument works with each edge held
fixed, and switches of two pairs connect all pairings.
Sum over all fifteen unordered pairings of $V$, varying all
three edges including $r$. This counts each matching pairing
$V$ internally exactly once, weighted by its $x$. These are
precisely the matchings pairing $V^c$ internally, so the sum
of the first terms is $3(3+6z_{V^c})$ from the three pairings
of $V^c$. Each four-set in $V$ enters the subtractions three
times. The common value is therefore $z_{V^c}-1$. In particular
$$
                C^r_{e\cup f}=z_{ef}+z_{V^c}-1\le3.            \tag{6}
$$
Now the second part of the eight-point check applies to
**every** $r$. All $x$ are at most two. In (5) the four edge
terms give the four $z$ terms involving $r$. The three $C^r$
terms give the other six $z$ terms minus three. Thus
$$
              4x(M)=\sum_{\{r,e\}\subset M}z_{re}-4.          \tag{7}
$$

## An obstruction modulo 23

Let $s$ count four-sets with $z_U=2$ and $q$ count ten-point
matchings with $x=2$. Multiply (7) by $x$ and sum. Using the
three splittings of each four-set gives
$$
  4(405+2q)+4\cdot405
     =3\sum_U z_U(3+6z_U)=3240+36s,\qquad 2q=9s.
$$
Of the 45 choices of $r$ let $n_0,n_1,n_3$ count the three
types $(0,6),(1,4),(3,0)$ respectively. Each four-set has
six choices for $r$ inside it and each matching has five
edges. Therefore
$$
            6s=n_1+3n_3,\qquad 5q=6n_0+4n_1 .
$$
Eliminating $s,q$ gives $24n_0+n_1=45n_3$. Since the three
counts sum to 45 this requires $45+23n_0=46n_3$, which is
impossible modulo 23. This finishes the proof.

## Replay

From this directory, keeping assertions enabled, run

~~~sh
for f in eight_remainder matching49
do
    g++ -O3 -std=c++17 -Wall -Wextra "$f.cpp" -o "/tmp/$f" || exit 1
    leancap-run "/tmp/$f" || exit 1
done
~~~
