# Removing reversible components before testing winding

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound on the remaining misses

Partially color the five-sets of a twelve-point ground $U$ with
three colors, different on disjoint sets. Write $M$ for the misses.
Choose **any** collection $G\subseteq M$ with the following properties.

* Each $C\in G$ has a private four-face $A_C$, meaning it extends to
  no other miss in $M$. The seven colored extensions of $A_C$ use
  all three colors.
* For every choice of one extending point of each color at $A_C$,
  the complement in $U$ of $A_C$ and these three points belongs to
  $G$.

The empty collection qualifies. Another choice is the collection of
all [active misses](Cone-Squares.md#active-misses-already-occur-in-private-components)
if each of them has a private face. Indeed a rainbow triangle of
opposite labels forces all three colors on the private extensions,
and every resulting transition leads to another active miss.

Set aside any collection $X$ of colored sites. For each $C\in M\setminus G$
consider the graph $H_C$ on $U\setminus C$ with edge $ij$ when
$D=U\setminus(C\cup\{i,j\})$ is colored and outside $X$.
Use the following test whenever all $C+i$ contain a colored site.
Give each exterior point $i$ a color $a_i$ from such a site in $C+i$.

> On every closed walk of $H_C$ the number of color changes is even.

The colors may be chosen separately at each miss. On a closed walk
the counts of steps between each of the three unequal color pairs
have the same parity by counting entrances and exits. Thus this is
the [earlier winding test](Unrestricted-Rows.md#a-test-on-labeled-pairs),
with arbitrary edges deleted and **no common-neighbor condition**.
There is an [extension to blank six-sets](#the-incidence-test) below.

**If the test holds at all $C\in M\setminus G$, either a reversible
component of $G$ already supplies 90 misses or**
$$
            |M\setminus G|+|X|+
            |\{C\in G:A_C\subset F\text{ for some }F\in X\}|
                        \ \ge\ 118.                              \tag{1}
$$
In particular $|X|\le28$ suffices for the sharp bound 90.
For $X=\varnothing$ the alternative to an odd private component
requires at least 118 misses **outside** $G$. There are no restrictions
on disjoint partners, and no privacy outside $G$ is needed.

For example, suppose every six-set contains a colored site and every
active miss has a private face. Suppose each inactive miss either has
a point in all its disjoint misses or has at most five disjoint misses.
The [two-star theorem](Opposite-Stars.md#one-colored-site-carries-the-obstruction)
assigns one colored site to each failing test. Take their union for
$X$. If the misses number less than 90, at least 29 distinct such
sites are necessary, and (1) also counts any private faces untouched
by this union. The same argument works with any shared deletion set
hitting the odd walks, however many disjoint misses occur.

## The incidence test

Use the [switching formula](Interlace-Switches.md#a-formula-in-complementary-middle-layers)
over $\mathbb F_2$. On six-sets choose $w(S)+w(U\setminus S)=1$.
For colored facets $E,F$ of complementary six-sets $S,H$ choose
incidence bits satisfying
$$
             x_{E,S\setminus E}+x_{F,H\setminus F}
                  =w(S)+J(c_E,c_F),                            \tag{2}
$$
indexing by sole points. Here $J(a,b)$ indicates that $b$ succeeds
$a$ cyclically. These equations are consistent separately at each
split since the palettes are disjoint and a nonempty pair of
palettes has a singleton side.

At a miss $C$ give each edge $ij$ of $H_C$ the bit
$$
          d_C(ij)=w(C+i)+w(C+j)+x_{D,i}+x_{D,j}.
$$
The incidence test asks for zero sum on every closed walk at each
$C\in M\setminus G$. At a nonblank $C+i$ let $E_i$ be a colored
facet of color $a_i$ and write $z_i=x_{E_i,(C+i)\setminus E_i}$.
If both ends are nonblank, adding (2) at the two splits gives
$$
        d_C(ij)=z_i+z_j+J(a_i,c_D)+J(a_j,c_D)
               =z_i+z_j+[a_i\ne a_j].                         \tag{3}
$$
Both vertex colors avoid $c_D$. Thus at a row with no blank
six-set the incidence test is exactly the stated color test.

Even (2) need only hold at splits used for (3) on $G$. Elsewhere
we may change the colored-site bits arbitrarily subject to vanishing
of the following graph on colored pairs. On every disjoint $C,D$
with unused pair $ij$ set
$$
                 R_{C,D}=w(C+i)+w(C+j)+
                 x_{D,i}+x_{D,j}+x_{C,i}+x_{C,j}.
$$
Equation (2) implies that vanishing by adding at the two splits.
For $C\in M\setminus G$ integrate $d_C$ along paths in each component
of $H_C$ to obtain $x_{C,i}+x_{C,j}=d_C(ij)$ there. At $C\in G$
use $E_i=A_C+i$ and set $x_{C,i}=z_i$. Equation (3) now gives
$R_{C,D}=[a_i\ne a_j]$ opposite every colored $D$, using (3)
also at sites set aside. The switching formula gives odd
interlacing and $PRP^{\mathsf T}=0$ for the four-face incidence
matrix on all five-sets.

## Erasing the private transitions

For $C\in G$ put $K_{C,D}=[a_i\ne a_j]$ for **all** disjoint $D$,
including misses. Take all other entries zero. Consider the signed
chain with coefficient $(KP^{\mathsf T})_{C,B}$ at $(C,B)$ of sizes
five and four, together with the reversed faces with these same
coefficients. At $C\in G$ and $B$ disjoint from it, this coefficient
counts the unequal color pairs on the three remaining points. Its
parity indicates that they have three different colors.

Write $C=A_C+x$. For a transversal of the three colors, the opposite
miss $B+x$ lies in $G$ by closure, and its chosen private face must
be $B$. Indeed if the point removed there were $y$, extending its
chosen face by each representative forces the corresponding color
by disjointness from the other two witnesses. Hence $A_C+y$ is
missed and $y=x$. This gives the reverse transition as well. Thus
each component has a single spare $x$.

The signed chain just constructed is a sum over the components.
In one component start with both orientations of each signed
private-face pair $(A,B)$. To each orientation add $x$ with
either sign, summing the two results. This gives exactly the
component's contribution. It is a cycle because the undoubled
private-face chain is a [cycle by reversibility](Private-Interlacing.md#parity-within-one-component)
and deleting the added point cancels. The parity of the number of
faces alternating from positive equals the component's interlacing
parity. Indeed the count on a reversal-invariant cycle is independent
of order by the same reference. Place $x$ last, when an interlacing
pair contributes exactly one orientation with $x$ positive.

If any component is odd, the [signed-pair theorem](Signed-Pairs.md#the-result)
on the eleven points off its spare gives 90 distinct members.
Otherwise our signed chain is an even cycle. The
[deletion identity](Symplectic-Interlacing.md#a-signed-cycle-with-odd-count)
now gives
$$
      P(K+K^{\mathsf T})P^{\mathsf T}=0,
        \qquad K+K^{\mathsf T}\text{ has even interlacing parity}.
$$
The calculation is linear in directed pairs, so it allows both
directions at once. Consequently $R'=R+K+K^{\mathsf T}$ is an
odd kernel graph supported on $M\cup X$.

Whenever $C\in G$ has $A_C$ in no member of $X$, row $A_C$ of $P$
on this support selects $C$ alone. Thus row $C$ of $R'P^{\mathsf T}$
vanishes. The star at $C$ can be removed while preserving both
identities, by the same deletion identity. Repeat for all such $C$.
The [unconditional 118-vertex bound](Curl-Pressure.md#result)
on the surviving graph gives (1).

A stronger version counts only the sites of $M\cup X$ lying in some
mod-two cycle of these sites, meaning a subfamily with every
four-face covered evenly. Indeed a column lying in no cycle is
independent of the others, so a row combination of $P$ selects it
alone and the star removal still works. Even among the sites on
cycles one component under sharing a four-face must contain at
least 118 sites, by [block restriction](Symplectic-Interlacing.md#a-signed-cycle-with-odd-count).
