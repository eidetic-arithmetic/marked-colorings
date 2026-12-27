# Opposite flags require a strict majority of one ordered pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Three sufficient cube inequalities

Keep the [tricolored split setting](Tricolor-Price.md#the-bounds).
Every active miss has a private four-face. Take the two
[matching cube tests](Matching-Squares.md#an-exact-projection),
with $m$ marks and $F$ flags, where a flag means an opposite
pair with $r_i=1$. Let $A$ be an antipode-free vertex set
with every incident edge marked. For each antipode of a
member of $A$ require an incident mark that does not meet $A$.

**Any one** of the following bounds on the six-cube would
imply at least 90 misses:
$$
 \begin{aligned}
                   m+F &\ge32+\tfrac75|A|,\\
           m+\tfrac45F &\ge32+\tfrac65|A|,\\
           m+\tfrac23F &\ge31+\tfrac53|A| .
 \end{aligned}                                                \tag{1}
$$
In all these questions we may suppose **no flag meets $A$**.
Also if there is no tricolored six-set, so $A$ is empty in
the application, **$m+\tfrac45 F\ge31$ would suffice**.
The [price with an extra unit per flag](Few-Flags.md#the-cube-inequality)
actually suffices to settle the case without tricolored six-sets.

## Which rows can pay for a flag?

Assume no odd private component, since otherwise 90 is known.
On each matching use the [common color and list construction](Tricolor-Price.md#one-common-color-and-the-incidence-bits).
Use for $A$ the blank transversals with tricolored complements.
Write $L(i)$ for the set of incident labels on the exterior
pairs of a miss $C$, leaving it empty at an isolated vertex.
Define $h(C)$ by counting blank pairs $ij$ with
$|L(i)|,|L(j)|\le2$ for which there is **one ordered pair**
$$
          (b_i,b_j)\in(L(i)\setminus L(j))\times(L(j)\setminus L(i))
$$
such that $b_{iq}=b_i$, $b_{jq}=b_j$ at strictly more than half of
the common labeled neighbors $q$. An empty common neighborhood
never contributes.

**Ties in the majority decisions can be chosen so that after
removing flags meeting $A$, each flag joins original inactive
misses and counts toward $h$ at both ends.** The removal uses
the [ordinary curl form](Matching-Squares.md#curl-and-removing-a-flag).
Flip the bit on the incident edge of a flag at a full star.
This removes that flag, and every changed square has both
directions marked at the center. No other pair bit changes.

Consider opposite retained sites with unused pair $ij$.
Two colored sites, or a colored site opposite an active
miss, have zero graph entry by the original equations and
private erasure. If an inactive miss is opposite a colored
site with no special endpoint, every entry in its list agrees
with the direct entry. Indeed the three edge labels on each
labeled triangle use at most two colors. The maps at $i,j$
distinguish the labels seen there, and the intermediate
term compares the two other labels. The parity around the
triangle is therefore zero. A special endpoint would put
the miss at a full star. This proves that after removal both
ends of any flag are misses.

For opposite misses $C,D$ we can assume neither meets $A$.
Thus the lists involve only ordinary endpoints, and no
labels are discarded at them. A tie at either inactive
end, including an empty list, can be chosen to make the
opposite bit zero, since this uses just one decision and
each retained site has a unique opposite. If $C$ is active,
the two extensions $C+i,C+j$ are monochrome in the **same**
color by [private comparison](Cone-Squares.md#active-misses-already-occur-in-private-components).
Each is nonblank. The incidence bit chosen on each of them
for $C$ is the bit at any colored witness there, and the
private erasure entry is zero at this blank pair. The same
holds at $D$ if active, so in that case the two split
equations cancel. Otherwise every common-neighbor entry
at $D$ uses two witnesses in those extensions of $C$ of
equal color, hence contributes exactly the two witness
bits plus $w(D+i)+w(D+j)$ in the
[incidence coordinates](Winding-Deletion.md#the-incidence-test).
Here $w(S)+w(U\setminus S)=1$ is the split bit convention.
This too makes the opposite bit zero.

It remains to consider two inactive ends with strict majorities.
Take any winning common neighbor $q$ at $C$ and $q'$ at $D$.
Write $b_i,b_j$ for the colors of $D-q+j,D-q+i$ respectively
and $a_i,a_j$ for the colors of $C-q'+j,C-q'+i$ respectively.
The split equations compare $a_i$ with $b_j$ and $a_j$ with
$b_i$. The opposite bit equals
$$
           [a_i\ne a_j]+[b_i\ne b_j]+J(a_i,b_j)+J(a_j,b_i).
$$
Indeed each winning incidence sum uses the two witness bits
on the endpoint splits, a comparison of the colors on the
intermediate split and the two endpoint split bits. Those
two split bits add to the same value at $C$ and $D$.
After substituting the two split equations all split bits
cancel with the direct opposite test.

As in the [cone square calculation](Cone-Squares.md#a-color-test-for-an-edge),
this is one exactly when $a_i=b_i$, $a_j=b_j$ and $b_i\ne b_j$.
If the first two $a$ labels agree or the two $b$ labels agree,
the other change indicator is canceled by the two tournament
bits. When both pairs differ, the two tournament bits differ
precisely for those two matching equalities, since $a_i\ne b_j$
and $a_j\ne b_i$. In particular fixing $q'$ determines both
labels at **every** winning $q$. The label $a_i$ avoids all
of $L(j)$ by disjointness, and $a_j$ avoids all of $L(i)$.
This proves the assertion, symmetrically at both ends.

## Averaging

For $\beta\ge0$ the expected value of $m+\beta F$ on our
matching and common-color construction is at most
$$
 \frac8{693}\left(21|M|+
     \sum_{C\in M\setminus G}\bigl(w(C)+\tfrac\beta2 h(C)
                              +t(z(C)-p(C))\bigr)\right)
$$
for each $t\ge0$. Here $w(C)$ is the list charge, $G$ the
active misses, and the [transfer counts](Tricolor-Price.md#averaging-and-the-row-calculation)
use virtual singletons only in $z$. The additional term counts
both ends of each possible flag with retention and omission
probability $8/693$.

These are the maxima of the summand multiplied by the indicated
denominator. They use all seven-vertex labelings with no rainbow
triangle, including those without a tricolor tip.

| $\beta$ | $t$ | Denominator | $r=0$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | $29/100$ | 300 | 2826 | 3463 | 3776 | 4100 | 4200 | 4000 | 3300 | 1500 |
| $4/5$ | $3/10$ | 30 | 270 | 331 | 374 | 410 | 420 | 400 | 330 | 150 |
| $2/3$ | $2/5$ | 15 | 128 | 162 | 184 | 205 | 210 | 200 | 165 | 75 |
| 1 | $1/2$ | 6 | 54 | 84 | 74 | 82 | 84 | 80 | 66 | 30 |

Use the [same row checker](tricolor_price.cpp) with its flag
option. It includes the additional 3,400,472 regular rows and
counts a pair for $h$ precisely by the two exclusive labels and
the strict inequality above.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -march=native -DFLAG_ROWS tricolor_price.cpp -o /tmp/tricolor_flags
leancap-run /tmp/tricolor_flags
~~~

For a right side $b+\alpha|A|$ in (1), subtract $\alpha r$
from each normalized entry. This accounts exactly for
$\alpha\mathbb E|A|$ by [transversal averaging](Tricolor-Price.md#a-weighted-cube-question).
The remaining maxima are $3043/300$, $302/30$ and $137/15$.
In each case multiplying the sum of 21 and this maximum by
89 gives strictly less than $693 b/8$. With no tricolored
six-set the second row gives $89(21+9)<693\cdot31/8$.
This proves all the reductions.
