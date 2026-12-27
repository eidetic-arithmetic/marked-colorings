# Two four-bit colorings and an arbitrary exterior quadratic

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Statement

Let $h$ be a binary antipodal point cubic on the $m$-sets of
$2m$ points. Suppose on the transversals of one perfect matching
its formula after naming the ends of the pairs is
$$
                    D(A)+D(B)+Q(z),                            \tag{1}
$$
where $A,B$ are disjoint sets of four bits each, $z$ consists
of the remaining bits, and $Q$ is quadratic. Here
$$
              D(v)=\begin{cases}
                    0 & |v|=2,\\
                    1 & |v|\ne2 .
                   \end{cases}
$$
The complement difference of $Q$ is necessarily one.
**There is a one-change geodesic to a complement.**

In polynomial form $D(v)$ is the sum of the four bits and
the two indicators of the all-zero and all-one vectors.
In particular all four triples are present in its cubic part.
Suppose the conclusion fails. We use two consequences.

* No monochromatic geodesic of length $m-2$ exists, by the
  [antipodal extension](Cut-Paths.md#relation-to-instability-in-consensus).
* No monochromatic geodesic can exchange all the pairs except
  three pairs of one of $A,B$, starting and ending with
  complementary transversals on the exchanged pairs. This is
  the [nonzero third difference obstruction](Disjoint-Cubic-Terms.md#proof)
  on the six remaining points.

We use repeatedly that cubic coefficients on any three
singleton pairs are unchanged when choices or counts on other
pairs are fixed, by the
[coefficient test](Matching-Sections.md#a-cubic-test-and-parallel-classes).
In particular on any set of free pairs containing at most
two from each of $A,B$, every pattern of pair counts has a
quadratic coloring in the remaining singleton choices, even
when outside pairs have been fixed full or empty.

## A mixed section

Choose $i\in A,j\in B$, take both points of $i$ and neither
of $j$, and fix the other three $B$ bits at any setting
of weight one or two. Write $g(u,z)$ for this mixed color,
with $u$ the three remaining $A$ bits. The same proof works
with the roles of full and empty interchanged. We show:

**Possibly after reversing the names of the bits in all three
positions of $u$,**
$$
                   g(u,z)=d(z)+[\,|u|=1\,],
        \qquad d(\bar z)=d(z),                                \tag{2}
$$
where $d$ is quadratic. The choice of reversal may depend on
the three fixed $B$ bits.

First, hold any two of the $u$ bits at opposite values. On
the last bit and $z$, complementary transversals must have
opposite colors under $g$. Otherwise use the
[matching theorem](Matching-Sections.md#the-theorem)
to cross these pairs monochromatically between complementary
transversals in the mixed section.

Here are details of the lift. Start the mixed crossing from
its given transversal, and at the preceding ordinary transversal
take bit $i$ equal to the unfixed $u$ bit. The two fixed
opposite $A$ bits can have been exchanged first in one
color. Indeed their two orders go through $00$ or $11$,
and we use the assignment making all four $A$ bits equal.
Throughout these two steps $D(A)=1$. Choose bit $j$ to give
the color of the mixed crossing, possible since the other
$B$ bits have weight one or two. Enter the mixed section
by filling $i$ and emptying $j$. After the crossing leave
it by dropping the old point of $i$ and adding the other
point of $j$. This last color is the initial one since all
of $A$ has been complemented, and $D(B)$ and $Q$ both change
under the respective flips. The resulting monochromatic path
leaves just the prohibited triple in $B$.

The weight-one and weight-two vertices in the three-cube of
$u$ form a six-cycle under the flips just considered. Each
edge relates a color at $z$ to the opposite color at $\bar z$.
Thus at each $z$ the three weight-one values agree, say at
$a(z)$, and the three weight-two values agree at
$b(z)=1+a(\bar z)$. Put
$$
                  k(z)=a(z)+a(\bar z)=b(z)+b(\bar z).
$$
The functions $a,b$ are quadratic and $k$ is affine.

Write $u=(p,q,l)$. The second difference on $p,q$ at $l=0$
is $g(000,z)+b(z)$, a constant since the cubic terms involving
$p,q$ and $z$ are absent. At $l=1$ the second difference is
the opposite constant by the cubic term on $u$. If necessary
complement all three bits in the notation so the former
constant is zero. Then
$$
 \begin{aligned}
 g(p,q,0,z)&= b(z)+(1+k(z))(p+q),\\
 g(p,q,1,z)&= a(z)+(1+k(z))(p+q)+pq.                          \tag{3}
 \end{aligned}
$$

For **either** fixed $l$, a monochromatic crossing of the
$p,q,z$ pairs in the mixed section, with $p=q$ at the start
and complementary transversals at the ends, is impossible.
Indeed take $i$ equal to the common value at the ordinary
transversal just before entering. The $l$ flip can precede
entry without cost since the other three $A$ bits are equal.
Choose $j$ to fit the crossing and leave the mixed section
as before. This again leaves just the triple in $B$.
The equality of the three bits here is read in their original
names if the notation was reversed.

## Forcing the complement difference in (3)

If $k$ is identically one, put $l=q=1$. The color on $p,z$
is $a(z)+p$ with complement difference zero. Use the matching
theorem for a monochromatic crossing, oriented by reversal
to start at $p=1$. At the end $p=0$, so we can flip $q$
without cost. This is a prohibited crossing with $p=q$ at
the start.

If $k$ is nonconstant, use $l=0$ and start at $p=q=0$.
We show how to cross the $z$ pairs monochromatically with
both $p,q$ flipped at some transversal with $k(z)=1$.
At such a vertex both flips preserve color by (3). The
ordinary $z$ steps have colors $b(z)$ whether $p=q=0$
or $p=q=1$. We specify which choice is needed at the one
part of the crossing which may leave the transversals.

Use the [quadratic order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
on $b$, with polar graph $V$. A component with all degrees
even has a fixed complement difference. Call those with
difference one odd here. The linear part of $k$ is
$V\mathbf1$, so some component has an odd-degree vertex $v$.
Choose ordinary paths with one change in each odd component
and none on the others, except for the prescription below.
In each odd component put its change last by rotation and
reserve the changing bit. Its orientation is free before
the change by reversing and complementing the monochromatic
prefix in that component.

* If the number of odd components is even, execute first
  the zero-change components. The $v$ step toggles $k$, so
  at one of its ends flip $p,q$. Then execute all the odd
  prefixes. Cross their reserved pairs monochromatically
  with $p=q=1$ by the
  [checkerboard step](Matching-Sections.md#the-checkerboard-step).
  At the pause all the reserved bits can be oriented freely
  and the checkerboard has even dimension. The empty crossing
  is allowed.
* If the number is odd, prescribe one change at $v$ on its
  component instead of zero, as allowed by the order lemma.
  Pause that component just before this step. Execute the
  other zero-change components and the odd prefixes. Cross
  the reserved bits together with $v$, again an even
  checkerboard. The two ends of this crossing have different
  $k$ values since only $v$ has odd degree among these bits.
  These values are known before choosing the checkerboard
  path, since its only bit affecting $k$ has prescribed
  initial orientation. If $k=1$ before the crossing, flip
  $p,q$ immediately before it and use the checkerboard step
  at $p=q=1$. Otherwise use it at $p=q=0$ and flip $p,q$
  immediately afterwards. Either way orient the checkerboard
  path by reversal to respect the prescribed choice on $v$.
  Finish the zero-change suffix of its component.

All the checkerboard sections have the required quadraticity,
since only $z$ pairs are moving there. This proves the
prohibited crossing also in the nonconstant case. Thus
$k=0$ identically, and (3) gives (2).

## Moving the full pair

For fixed $i,j$ as above let $u,v$ be the triples of bits
remaining in $A,B$ respectively. Call a triple interior if
its weight is one or two. On the product of the two interiors
the mixed color has the form
$$
            g(u,v,z)=d(z)+\epsilon(u)+\epsilon(v),             \tag{4}
$$
where $\epsilon(w)=[\,|w|=1\,]$ and $d$ is quadratic with
$d(z)=d(\bar z)$. In fact (2) gives the difference
$\epsilon(u)+\epsilon(u')$ at any two interior $u,u'$ with
$v$ fixed and interior, independently of the possible reversal
of names. Use the same fact for $v$ with $u$ fixed, interchanging
the roles of full and empty. This proves (4).

There is a two-flip path in $u$ between two interior triples
of the same weight, through a constant triple, with no change
in mixed color when $v$ is fixed and interior. For the choice
in (2) use weight two through $111$, or in the reversed names
weight one through $000$. Either endpoint can be prescribed
among triples of that weight.

Choose such a path for $u$ with $v$ held at an interior value.
We also need a path of this kind on $v$ starting afterwards.
The choice of constant triple in (2) for $v$ is independent
of the interior $u$ held fixed. Indeed it is the choice of
which second difference in (3) vanishes, and a second
difference on two $B$ bits cannot depend on an $A$ bit by
the cubic coefficient test. The same independence holds for
the $u$ path. Thus take the initial $v$ of the needed weight,
execute the two $u$ flips and then the two $v$ flips. On the
remaining $z$ pairs use a monochromatic crossing with these
terminal triples fixed, possible by (4) and the matching
theorem. Choose its starting transversal for the four preceding
flips. These steps together have one color.

Enter this mixed path by filling $i$ and emptying $j$ from
an ordinary transversal. Either choice of the initial point
of $i$ can be used. Adjust the initial point of $j$ to obtain
the color of the path, since the three remaining $B$ bits
are interior. The two entrances give the very same mixed
path and the same terminal set. We have now made
$1+4+|z|=m-3$ monochromatic exchanges.

Let $s$ be the unflipped pair of the triple $u$. At the end
drop the original point of $i$ and fill $s$. This is a legal
next geodesic step for either entrance. The two resulting
sets have $s$ full and $j$ empty, and differ only in the
choice on $i$. Among the original $u$ bits other than $s$
one is zero and one is one, by their two-step path through
the constant triple. So the two new $A$ triples off $s$ have
weights one and two. By (2) for $s,j$ their colors are
opposite. One continues our monochromatic path to length
$m-2$, the required contradiction.
