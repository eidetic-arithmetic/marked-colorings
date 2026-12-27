# Balancing an internal cube against separated exterior choices

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Exterior choices](Exterior-Block-Hosts.md#the-condition-excluded) ·
[Clean readings](Five-Strict-Sum.md#four-clean-readings) ·
[The previous threshold gap](Five-Exterior-Order.md#theorem)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
take any complementary monotone extension. Write $r,q,t$ for
the first three distances attaining excess at least three,
four and five, and put $m=n-t$. Then
$$
      m\ge r\quad\Longrightarrow\quad
      n-q>\frac87(r-965255).                                   \tag{1}
$$
Thus this case has a gap proportional to $r$ for large $r$.
The proof uses no relation between the weights and $r$.

We prove a more general obstruction for complementary binary
labels on $J(2n,n)$, with $2sn+3$ labels, $s$ a nonnegative
integer, Hamming distance at most $2s+1$ on exchanges and $r$
the first three-unit distance. Split the ground into parts of
sizes $2t,2m$, $t+m=n$, and match the $2t$ internal points in
$t$ pairs. Use as internal choices all transversals $x$ of
the matching, writing $-x$ for their complements. We identify
each transversal with a vector of $t$ signs, with a fixed
ordering on each pair. Fix complementary $m$-sets $K,V$ in
the exterior part.

Suppose on the single cube $xK$ we have disjoint lists of
$s$ labels per internal point, giving exactly its membership
indicator up to fixed individual sign reversals. Suppose the
remaining labels together have at most $c$ different readings
$h(x)$ there. Put
$$
              b=c+10\binom{15}7(2^c-1).
$$
Then it is **impossible** to have
$$
       t>b,\qquad 1\le k_0=m-r+b+1\le L=\lfloor m/8\rfloor .   \tag{2}
$$
In particular there is no hypothesis on the lists at any
of the other exterior choices used below.

## Two elementary tools

First, any $b$ continuous odd real functions on the
$b$-skeleton of $[-1,1]^t$, $t>b$, have a common zero.
Indeed take $t$ linear forms on $\mathbb R^{b+1}$ with
any $b+1$ independent. On the unit sphere divide them
by the $(b+1)$st smallest absolute value and clip each
to $[-1,1]$. This gives a continuous odd map to the
skeleton. Apply Borsuk–Ulam.

Second, assign to each state in a finite binary cube a
distinct real number. We give ten continuous real tests of
a nonnegative measure on that cube. If two nonzero measures
pass the tests with equal values and each has connected
support of Hamming diameter at most two, they have a common
state in their supports. Connectivity uses steps of distance
one.

Indeed such a support either has at most four states or
is contained in a radius-one ball whose center belongs to
the support. To see this take a path of length two with
distinct ends and translate its middle to zero, its ends
then being two distinct unit vectors. Every further state
of weight two must contain both units. If their sum occurs
there can be no third unit vector.

For a measure of masses $p_a$, let $\lambda$ be its fifth
largest mass, taken as zero if there are fewer than five
states. Retain $\max(p_a-\lambda,0)$ at each state. Distribute
the remaining mass to the bitwise medians of triples of
distinct states, with probabilities proportional to the
product of their three original masses. This is continuous
even when no such triple has positive mass, since the mass
to distribute then vanishes. For the supports in question
this operation preserves total mass and introduces no new
state. Indeed in a radius-one ball every such median is
the center. The new support has at most five states. Use
as tests its moments of orders zero through nine in the
assigned real numbers. Equal moments now give equal measures
after the operation by the Vandermonde identity on the at
most ten distinct numbers.

## The balancing point

Assume (2). Use the [sixteen exterior blocks](Exterior-Block-Hosts.md#the-condition-excluded)
with the hosts containing index 1 and their fixed path
prefixes of length $k_0$. Choose each block and the fixed
$h_0=m-8L$ extra points so that on every tested choice
$T$, including the path prefixes, except possibly at $K,V$
themselves,
$$
                      k_0\le d(K,T)\le m-k_0 .                 \tag{3}
$$
For example split every block as evenly as possible between
$K,V$, using opposite roundings on eight blocks each if
needed, and split the $2h_0$ remaining points evenly.
A host has at least $8\lfloor L/2\rfloor$ points of each
kind and a path can change either count by at most $L$.
This suffices for $L\ge2$. For $L=1$ we have $k_0=1$
and only $K,V$ can fail (3). The lists at those choices
are already exact by hypothesis and complementation.

At any internal transversal $x$ and exterior choice $T$
write $Z(x,T)$ for the state consisting of all the non-list
readings and the error bits of the lists relative to the
membership indicators. We reverse any prescribed signs once
and for all. At $K$ the error bits vanish.

For a point $z$ of the $b$-skeleton let $\mu_z$ be the
product distribution on corners with mean vector $z$.
Choose $0<\eta<4^{-b}$. Let $\nu_z$ be the corresponding
product distribution with means obtained by clipping
$z_i/\eta$ to $[-1,1]$. Apply the first tool to these odd
differences of tests at $z,-z$.

* Test the $\mu_z$ masses of the $c$ readings $h(x)$.
* For every nonempty subset $A$ of the $c$ readings and
  every host $S$, restrict $\nu_z$ to $h(x)\in A$, without
  normalizing, and push this measure to $Z(x,T_S)$. Use
  the ten tests of the second tool.

All tests are continuous. There are $b$ odd differences,
so let $z$ be a common zero. Write $G$ for the support
of $\mu_z$ and $F$ for that of $\nu_z$, both faces read
on corners. We have $F\subseteq G$, and their opposite
faces are the supports at $-z$. The diameter of $G$ is
at most $b<r$ by (2). In particular the common support
of the readings on $G,-G$ has diameter at most two,
using the exact lists at $K$ and the definition of $r$.

## Every erroneous coordinate is detected by the reading

For $x\in G\cup(-G)$ the excess of $xK,xV$ is
$3-D(h(x),h(-x))\ge1$, where $D$ is Hamming distance.
For $T$ other than $K,V$ both segments via $xT$ have
length less than $r$ by (3).
Their excesses add to the original excess plus twice
the number of labels agreeing at the ends but different
at the intermediate vertex. Thus there is **at most one
error among all the internal lists** at $xT$, since the lists
are correct at both ends and the sum is at most four.

Suppose there is such an error on a point of pair $i$
at $xT$ with $x\in F$. Let $G_i$ be the half of $G$
where the bit $i$ equals $x_i$, allowing the whole face
if this bit is fixed. Then
$$
                  h(G_i)\cap h(-G_i)=\varnothing .             \tag{4}
$$
Indeed otherwise take $y,w\in G_i$ with $h(y)=h(-w)$.
Compare $xT$ to $yK$ and $wV$. Each total distance is
at most $b+m-k_0<r$. The non-list readings at the two
comparison points are complementary and so contribute
$2sm+3$ to the sum of the Hamming distances. The lists
give the internal baselines plus two, since the one
erroneous label has the same prescribed bit at all three
vertices. Thus the sum of excesses is five, impossible.
For an error at $xT$ with $x\in-F$ this gives the same
(4) with $G_i$ chosen by $-x_i$.

Write $\sigma$ for the chosen value of bit $i$ on $G_i$
and $A_i=h(G_i)$. Since $h$ has the same distribution on
$\mu_z$ and $\mu_{-z}$, (4) implies
$$
          p=\mu_z(G_i)\le \Pr_{\mu_z}(h\in A_i)
                     =\Pr_{\mu_{-z}}(h\in A_i)\le1-p .
$$
The value $\sigma$ occurs in $F$, so this bit must be
free on $F$. Indeed a bit fixed by clipping has strictly
more than half the original mass. Thus $|z_i|<\eta$ and
$1-2p<\eta$. On $G$ the mass of $h\in A_i$ outside $G_i$
is less than $\eta$, and on $-G$ the mass of
$h\notin A_i$ outside $-G_i$ is less than $\eta$.

Every corner of $F$ has $\mu_z$ mass at least $4^{-b}$:
the originally free coordinates number at most $b$,
and clipping either selects a majority value or leaves
both probabilities greater than $1/4$. The same holds
on the opposite side. Consequently
$$
        x_i=\sigma\quad\Longleftrightarrow\quad h(x)\in A_i
                      \qquad(x\in F\cup(-F)).                   \tag{5}
$$

## A common face for all the tests

Let $D_0$ be the set of pairs in error anywhere on the
two clipped faces at any of the tested exterior choices.
For each such pair use one test (5). These are all free
coordinates of $F$. Fix them to the indicated $\sigma$
on both $F$ and $-F$. The resulting two nonempty subcubes
are exactly the restrictions to
$h\in A=\bigcap_{i\in D_0} A_i$, using the full set of
readings for an empty intersection.

On these two subcubes every list outside $D_0$ is exact
for every tested exterior choice. At a given host the
states $Z(x,T_S)$ on either subcube have connected
support and diameter at most two. Indeed the varying
internal lists pay the whole internal baseline, leaving
at most one change along each edge and at most two
between any two corners. The prescribed bits of the
remaining lists are fixed and identical on the two
subcubes. The ten tests for $A,S$ therefore give an
actual common state. This holds at every host separately.
But read the two subcubes as the two internal sides
in the [exterior obstruction](Exterior-Block-Hosts.md#the-condition-excluded),
using the family of internal choices $G$ and its
two subfamilies obtained by taking the first subcube
and the negative of the second one. The remaining
lists on $D_0$ are part of the residual readings there,
and equality of their error bits gives equality of
those readings. This is impossible.

## Application to five units

Suppose (1) fails. Then $m\ge r$ and
$$
             m+t-q=n-q\le\tfrac87(r-965255).
$$
This forces $r>965255$, $t-q\le r-2$, $m<2r-2$ and
$n-q\le2r-2$. Also $t\ge2r-1$, since two distances
at most $r-1$ can contribute at most four excess.
Hence $q=t-(t-q)>m$.

Use $p=r-1$. All hypotheses of the
[rank test](Five-Row-Range.md#result) hold, including
$m<2p<t$. Hence the [outer readings](Five-Crossing-Columns.md#common-realization-on-the-outer-ranks)
are exact. As in the [two comparisons](Five-Strict-Sum.md#the-two-comparisons)
and [four clean readings](Five-Strict-Sum.md#four-clean-readings),
the entire band from rank $p$ to rank $t-p$ has exact
lists and just four possible remaining readings. Indeed on
each strictly interior rank $a$ both disjoint comparisons
have distances $p+a,p+t-a>2p\ge n-q$, giving the required
nonnegative excess, and the two distances to the endpoints
are below $q$.

Match internally within each of the two pools of size
$t$ on this interval, with one cross pair if $t$ is odd.
All transversal ranks are $\lfloor t/2\rfloor$ or
$\lceil t/2\rceil$ in the band. Take $c=4$, so $b=965254$.
Now $t>b$ and $1\le m-r+b+1\le\lfloor m/8\rfloor$ by
the assumed failure. This contradicts the cube obstruction
and proves (1).
