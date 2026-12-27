# Predicting unclean directions from a short message

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Sampled entropy](Sampled-Entropy.md) · [Block refreshment](Block-Refreshment.md)

## The gain on the unclean count

Take an antipodal palette on the $n$-sets of a $2n$-point
ground, with exchange bound $2s+1$, for **bounded** integer
$s\ge1$. Use $s$ disjoint designations per point, with total
mean comparison error $Q=O(\sqrt n)$. The constants may depend
on the bounds for $s$ and $Q/\sqrt n$. Use a uniform matching
and partition its directions randomly into $k$ almost equal
blocks, $2\le k\le n^{1/5}$. Use uniform transversals, with
$e_i(x)$ and $a_i(x)=e_i(x)+e_i(x^i)$ as in
[the block reduction](Block-Refreshment.md#a-reduction-to-conditional-coding).

For any specified block $B$ one can take a list of pilot
directions $S\subseteq B$, a message $G$ depending on the input,
and a set $I\subseteq B$ containing $S$ and determined solely
by $G$, the exterior bits and the pilot input bits. The pilot
list is chosen **before** seeing any input bits. With expectations
over the matching, partition and input, one has
$$
 \begin{aligned}
     \mathbb E|S|&\ll k\sqrt n,\qquad
     \mathbb E|I\setminus S|\ll \sqrt n/k,\\
     H(G\mid\text{exterior and pilot input bits})
                           &\ll k^{1/3}\log(2n),\\
     \mathbb E\sum_{i\in B\setminus I} a_i
                           &\ll \frac{\sqrt n}{k^{5/3}}
                                                \log(2n).      \tag{1}
 \end{aligned}
$$
The matching, partition and pilot lists are understood as
given in the entropy. The message uses only comparison errors at
pilots. The bounds hold simultaneously on averaging over blocks,
or after summing with a factor $k$ on the right. This gains a
factor $k^{1/6}$ up to a logarithm over
[exterior prediction](Block-Refreshment.md#selecting-the-unclean-directions-before-coding).
The additional message matters. That theorem's refreshment
requires selection independent of the current block, so (1)
does not substitute directly into it.

## One designation at a time

Number the designations on each direction from $1$ to $2s$
in any order fixed by the matching, using an order determined
by its own two points. For one such index write $z_i(x)$ for
the corresponding error bit at $i$. Choose each $i\in B$ as a
pilot independently with probability $p$, and use the message
$(z_i)_{i\in S}$. Write $h(p)$ for its conditional entropy given
the exterior and pilot input bits, averaged over the matching,
partition and lists. We prove
$$
    h(p)\ll \log(2n)
      \left(1+
       \left(\frac{p\sqrt n}{k^{3/2}}
                 +\frac{p^2 n}{k^{7/2}}\right)^{2/3}\right).    \tag{2}
$$

Here and in the proof below the graph of patterns uses only
the error bits at pilots. The domain cube varies $B\setminus S$
with all other bits fixed. The sampled lists affect the domain,
so we give the incidence estimates explicitly. After making
these estimates one can use exactly
[the flow and rare-set argument](Sampled-Entropy.md#projected-edge-flows)
with its expectations also over matching, partition and fixed
bits. Cube dimension zero costs nothing.

At a corner, use **unclean** for a direction where $a_i>0$.
A clean step changes at most one nonmoving error. No pilot
designation moves among the varying inputs. Thus projecting
to these error bits is just projecting the corrected list
and possibly reversing coordinates. In particular four clean
steps on a square trace stays and immediate reversals.
An arbitrary step changes $O(1)$ errors. The number
$U$ of unclean directions, counted on the entire matching
before partitioning, has
$$
                   \mathbb E U\ll\sqrt n,\qquad
                   \mathbb E U^2\ll n .                        \tag{3}
$$
For the second estimate write $T(x)=\sum_i e_i(x)$,
$T'(x)=\sum_i e_i(x^i)$. On the full layer $T$ has mean
$Q$ and changes by $O(1)$ per exchange. Its variance is
$O(n)$ by revealing a random $n$-set in order and coupling
two possible next choices by their transposition. On each
fixed cube, $T-T'=2\sum_i D_i e_i$ with
$D_i=(I-\operatorname{flip}_i)/2$. By self-adjointness
and commutation,
$$
  \mathbb E_x(T-T')^2
   =4\sum_{i,j}\langle D_j e_i,D_i e_j\rangle
   \le4\sum_{i,j}\mathbb E_x(D_j e_i)^2=O(n).
$$
Indeed each step changes only $O(1)$ error bits. Use
$U\le T+T'$.

## Clean groups before choosing the pilots

With matching and corner fixed, group the clean steps by
the actual designation with the sole changed nonmoving error,
allowing a blank. The sum of square roots of the group sizes
is $O(\sqrt n)$ except with probability $\exp(-\Omega(\sqrt n))$
by [the hidden error bound](Free-Squares.md#good-and-bad-edges).
This bound holds also with a direction $i$ fixed and
the steps $j$ clean both at $x$ and $x^i$ grouped by the
ordered pair of their readings. Indeed in each of the two
exchange arrays off $i$ remove the at most two row and two
column exceptions per line by the
[owner arrows](Concentrated-Owners.md#a-matrix-of-changes-at-one-vertex).
Include a blank whenever no such error changes. For each
remaining row and column the two nonblank names, one at
each corner, are fixed whenever present. Thus each line
has at most four ordered pairs including the choices of
blanks. Cauchy–Schwarz on the row and column counts gives
the same bound on the sum of square roots of the normalized
sizes up to a constant. The exponential moment argument
for sampling a matching there then applies unchanged.
Condition on the corner and on the specified matched pair
before sampling the remaining matching. A union bound permits
all choices of $i$ at once. All exceptional probabilities
can pay a polynomial bound on the counts.

We detail the partition cost used below. A prescribed set
of $r\le4$ distinct matching directions lies in $B$ with
probability $O(k^{-r})$. After conditioning on at most three
specified directions in $B$, a group of $v$ other directions
has expected square root of its size in $B$ at most
$O(\sqrt{v/k})$ by Jensen. Excluding more directions, for
instance the pilots, does not increase this bound.

## Flow costs

Recall that for each oriented pattern edge, the
[flow estimate](Sampled-Entropy.md#projected-edge-flows)
uses the Euclidean norm over directions of its incidence
at a vertex and the Euclidean norm over pairs of directions
of its square circulation assigned to a vertex. These costs
are summed over pattern edges and averaged over vertices.

For a group of clean moves with the same nonblank reading,
the owner must be in $B$ and sampled. Each qualifying move
has index distinct from the owner. Thus the cost is at most
$O((p/k)\sqrt{v/k})$ in expectation for a group of size $v$,
giving $O(p\sqrt n/k^{3/2})$ in total. Count unclean steps
individually. Besides the direction in $B$, a changed pilot
requires another direction in $B$. There are $O(1)$ choices
of the error changed on that step. This costs
$O(p\mathbb E U/k^2)$ in total.

For nonzero circulation at least two distinct pilot bits
must change somewhere on the square. Their owners are distinct
because we use just one designation per direction. Both are
different from the two varying directions. Thus for a fixed
raw square the probability of a charge is $O(p^2/k^4)$.
All squares with adjacent unclean steps together cost
$O(p^2\mathbb E U^2/k^4)$ by direct counting at a corner
with two such steps.

On every remaining square with a nonzero circulation, an
unclean step changes the projected pattern. Indeed if all
moving steps were clean, a closed walk of at most three
single-bit moves would have zero circulation, and a square
with all four clean is already excluded. Assign to a corner
with a changing unclean step $i$ and an adjacent changing
clean step $j$. Such a corner exists since a nonzero
circulation uses at least three moves. There are distinct
changed pilot bits on these two steps: if both steps
changed just the same bit they would cancel, as would the
other two.

For fixed $x,i$ group by the two raw clean readings in
direction $j$ at $x,x^i$. This fixes the entire projected
square for any sample. For a qualifying assignment the index
$i$ and the owners of the two distinct witnesses must belong
to $B$, with both witnesses sampled. For the unclean witness
there are $O(1)$ choices and the clean witness is prescribed.
Hence a group of size $v$ costs at most
$O((p^2/k^3)\sqrt{v/k})$, since eligible $j$ differ from
all three specified indices. Summation costs
$O(p^2\sqrt n\,\mathbb E U/k^{7/2})$. This and (3) give
the two terms of (2) inside the power. The
[rare-pattern argument](Sampled-Entropy.md#rare-patterns-force-mass-on-rare-edges)
gives (2), since both the number of bits and the dimension
are at most $n$.

## From information to a selector

Write $X_i$ for the random input bit of direction $i$. In
the following calculations fix the exterior, matching and
partition, or average over them in every term. We have
$$
 h(p)=\mathbb E_S H((X_i,z_i)_{i\in S})
                       -p|B|\log 2 .
$$
Thus $h$ is concave by the decreasing conditional entropies
in the derivative of the first term. For fixed $S$ let
$W_S=(X_i,z_i)_{i\in S}$. Differentiating by each inclusion
probability gives
$$
 \begin{aligned}
    \mathbb E_S\sum_{i\notin S,\ i\in B} H(z_i\mid W_S,X_i)
       &=(1-p)h'(p)+
            \mathbb E_S\sum_{i\notin S,\ i\in B} I(X_i;W_S)\\
       &\le (1-p)h'(p)+h(p)\le h(p)/p .                       \tag{4}
 \end{aligned}
$$
Indeed the unsampled input bits are independent given the
pilot input bits, so the information sum is at most the
entropy of the pilot errors given those bits.

For each unsampled $i\in B$, predict $z_i$ by its conditional
majority given $W_S,X_i$. Include $i$ in the selector when
either value of $X_i$ would predict an error, taking the
prediction zero on an impossible conditioning. Thus the
selector uses only $W_S$ and exterior information. The
mean mass of missed errors on these directions is at most
$h(p)/p$ by (4). Their total selected count in expectation
is $O(Q/k+h(p))$. Indeed except where a posterior probability
of $X_i$ given $W_S$ is below $1/4$, selection implies that
the posterior probability of $z_i=1$ is at least $1/8$.
The total expected number of exceptions is $O(h(p))$ by
the information sum in (4), using the positive relative
entropy cost of such bias from a fair bit.

For the errors at the flipped ends $x^i$, the same missed
mass bound applies up to the total number of unclean steps
changing the pilot message. Indeed with the same message at
the two ends the selection of $i$ is identical, and $x^i$
has the uniform law too. We need compare selections only
when there is an error at an end, hence on unclean steps.
The extra expected count is $O(p\sqrt n/k^2)$ by the
individual unclean incidence bound above.

Take $p=k^2/\sqrt n$. Now (2) gives $h(p)\ll k^{1/3}\log(2n)$.
Repeat for the $2s$ choices of designation, taking the union of
their pilots and selectors, and concatenating their messages.
Giving all pilot input bits in the entropy can only lower
each conditional cost. This proves (1); deterministic pilot
lists with the same averaged bounds up to constants follow
by minimizing the sum of the four costs normalized by their
respective bounds.
