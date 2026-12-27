# When the signed matching bound cannot be attained by a multiset

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

## Results

Let $N(h)$ be the minimum size of a multiset of five-sets on
twelve points such that every perfect matching retains at least
$h$ members, counting multiplicity. A site is retained if it
contains no matched pair. Let $Z_A(h)$ allow signed integer
weights on sites, requiring the same nonnegative excess on
every matching. Then
$$
 \begin{aligned}
 Z_A(8+16t)&=34+66t &&(t\in\mathbb Z),\\
 N(8)&\ge35,\\
 N(8+16t)&=34+66t &&(t\ge2).
 \end{aligned}
$$
In particular the eventual signed value of the excess on this
progression need not be its initial ordinary value. At equality
in the signed bound there is a four-set $U$ such that **every**
retained count is
$$
             8+16t+8[M\text{ pairs }U\text{ internally}].        \tag{1}
$$

The same calculation gives
$$
 N(1)\ge7,\quad N(2)\ge11,\quad N(4)\ge19,\quad
 Z_A(9+16t)\ge40+66t.
$$
The [signed values](Signed-Profiles.md#the-signed-optima) at
one, two and four are exactly six, ten and eighteen, respectively. Only the bounds for signed
inputs automatically translate by the [Witt design](Witt-Period.md#the-exact-density-obstruction).

## Floors and small tables

Use the [two conditional counts](Matching-52.md#two-conditional-means)
$T_e,B_{e,f}$ and pad smaller putative examples with positive
sites. For fixed disjoint edges $e,f$ the sum of the 105 excesses
on the remaining eight points is $J=12B_{e,f}-105h\ge0$.
The sum through any further edge is $-15h$ modulo six.

* At $h=1,9$ we have $J\ge21$ by summing the seven third-edge
  sums at one point. Thus $B\ge11,81$ respectively. At
  $T=10,73$ respectively, the nine entries of $B$ in each row
  have total slack one. This is impossible since
  [the residues of $B$](Matching-44.md#two-nested-congruences)
  are $u_k+u_l$ modulo four and the floor is odd. At least five
  of the ten $u$ values have the same parity, giving at least
  four positive slacks on any of those rows.
* At $h=2$ the sum $J$ is six modulo twelve. Six itself is
  excluded by the [single-matching cancellation](Matching-44.md#a-cancellation-on-eight-points),
  so $B\ge19$.
* At $h=4$ the mean gives $B\ge35$. The
  [parity proof excluding row slack five](Matching-52.md#two-conditional-means)
  applies at $T=32$ since replacing 105 by 35 is an even change.
  More explicitly, add 70 to all $B$ and one to all $u$
  modulo four. The slacks and the congruence are then precisely
  those of the proof at 105. Thus $T\ge33$.
* At $h=8$ the mean gives $B\ge70$ and $T\ge63$.
  The [density obstruction](Witt-Period.md#the-exact-density-obstruction)
  gives $L\ge34$ for integral weights.

In each case $10T\ge9\min B$ and $21L\ge11\min T$. This proves
the indicated signed floors at one, two and four. Run the
[degree and row enumeration](Eight-Remainder.md#finding-a-first-edge)
with the following parameters. The $T$ entries are generated
by rows from sorted degree residues modulo ten. Subtract the
least feasible second-edge slacks on rows of budget below 27
and test the remaining degrees. For each completed table
impose the [common four-set lower bounds on all triples](Matching-52.md#a-common-quantity-on-four-points).

| $h$ | $L$ tested | $T$ floor | $B$ floor | Degree lists | Completed | Passing triples |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 6 | 11 | 11 | 7 | 2 | 2 |
| 2 | 10 | 18 | 19 | 64 | 4 | 4 |
| 4 | 18 | 33 | 35 | 116 | 2,235 | 4 |
| 8 | 34 | 63 | 70 | 1,240 | 3 | 2 |
| 9 | 39 | 74 | 81 | 6 | 0 | 0 |

At nine no table survives even with signed weights. For
**nonnegative** weights at one, two and four try all lifts
$0\le d_i\le L$ of the degree residues with sum $5L$. At every
pair the actual co-occurrence must satisfy
$$
 \max(0,d_i+d_j-L)\le
    (L+2d_i+2d_j-T_{ij})/5\le\min(d_i,d_j).
$$
The [checker](matching49.cpp) finds no lift in any of these
ten tables. This proves the ordinary bounds.

## Why the excess is supported on one event

By signed translation it suffices to classify the profile at
$h=8$, $L=34$. In both surviving tables the twelve points split
into $U$ of size four and $V$ of size eight, with $T=70$ inside
$U$, 66 inside $V$, and 63 across. Through any crossing edge the
mean retention is $8\cdot63/63=8$. All those matchings therefore
have zero excess.

Fix three edges so the remaining points are two on one side
and four on the other. On these six points the excess $v$ is
supported on the three matchings containing the pair of the
two-point side. It belongs to the span of edge indicators and
the constant, by inclusion-exclusion on each surviving site.
On any one of the three matchings $P$ the
[six-point identity](Eight-Remainder.md#when-a-third-edge-leaves-just-three-units)
becomes
$$
              \sum_Q v(Q)+2v(P)=4v(P)+\tfrac13\sum_Q v(Q).
$$
Hence the three values coincide. This permits changing the
pairing of $U$ while fixing $V$, or switching any two pairs
inside $V$ while fixing $U$. Such switches connect all pairings
since one may install each desired edge in turn. The excess
is constant on all $3\cdot105=315$ internal matchings. Their
proportion is $1/33$, and the mean excess is $34\cdot8/33-8$.
This proves (1).

For an ordinary site, condition on pairing the two parts
internally. A site meeting $U$ in one point survives with
probability $24/105$. A site meeting it in two survives with
probability $(2/3)(60/105)=8/21$. Every other size has
probability zero. The conditional mean is at most
$34\cdot8/21<16$, contradicting (1). This is where positivity
is essential.

## An explicit signed optimum

Take $U=\{0,1,2,3\}$ and a distinguished point 11 outside $U$.
On sites avoiding 11 place weights $(-4,1,0,0,3)$ according as
they meet $U$ in $0,1,2,3,4$ points. Put weight 23 on
$U\cup\{11\}$ and zero on the other sites through 11. The total
is $-4\binom75+4\binom74+3\binom71+23=100$.

Write $r$ for the number of pairs in $U$ and $b$ for whether
the partner of 11 is in $U$. Among sites avoiding 11 the counts
by intersection with $U$ are obtained by multiplying one factor
$1+z(s_i+s_j)$ per pair, with $s_i=x$ on $U$, zero at 11 and
one elsewhere. Read the coefficients of $z^5x^j$.

| $(r,b)$ | $j=0$ | 1 | 2 | 3 | 4 | Total weight including the site through 11 |
|---|---:|---:|---:|---:|---:|---:|
| $(0,0)$ | 11 | 36 | 42 | 20 | 3 | 24 |
| $(0,1)$ | 4 | 28 | 48 | 28 | 4 | 24 |
| $(1,0)$ | 4 | 40 | 52 | 16 | 0 | 24 |
| $(1,1)$ | 0 | 24 | 64 | 24 | 0 | 24 |
| $(2,0)$ | 0 | 32 | 80 | 0 | 0 | 32 |

The site through 11 contributes exactly in the first row.
Subtract one Witt design to obtain total 34 and (1) at $t=0$.

## A nonnegative realization

For demand 40 use the 22 masks in [cyclic_cover](small_covers.py).
Fix the four points of $U$, rotating the remaining eight
points cyclically. Take each distinct member of each orbit once,
doubling the orbits of 692 and 1362. The 156 distinct sites give
166 occurrences. The checker finds weight 40 on the 10,080
crossings and 48 on the 315 internal matchings. Addition of
Witt designs gives equality at every $t\ge2$. Only $N(24)=100$
remains to decide the first term of ordinary equality.

There is a second construction at demand 56.
Use the 31 masks in [the construction](small_covers.py).
Identify $U$ with the numbers $0,\ldots,3$ and its complement
with $4+j$, $0\le j<8$. Translate by a three-bit vector $v$,
adding the low two bits to $U$ and all three bits to $j$,
in both cases by bitwise exclusive or. Use each **distinct**
translate of each mask once, with one additional copy of the
orbit of 31. The 224 distinct sites give 232 occurrences.
For every matching the checker sums the total minus its pair
counts plus its counts on unions of two distinct pairs. This
is exact since no site can contain three pairs. It gives 56 on
the 10,080 crossings and 64 on the 315 internal matchings.
Adding Witt designs proves the progression for all $t\ge3$.

## Replay

~~~sh
for h in 1 2 4 8 9
do
    g++ -std=c++17 -O3 -Wall -Wextra -DCOVER_$h matching49.cpp -o /tmp/small-cover
    leancap-run /tmp/small-cover
done
python3 -B small_covers.py
~~~
