# Pilot advice at a cost depending only on transfers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Pilot selectors](Pilot-Selectors.md) · [Sampled entropy](Sampled-Entropy.md)

## The transfer parameter

Use the hypotheses of [pilot selection](Pilot-Selectors.md#the-gain-on-the-unclean-count)
with the same bounded $s$. At a matching corner $x$, let
$V(x)$ count directions $i$ meeting **both** conditions:

* some designation of $i$ does not change its sign on the step;
* some designation of a different direction changes its sign.

In particular no change on the extra labels alone is counted
in the second condition. Write
$$
    \theta=\mathbb E V/\sqrt n,\qquad \zeta=\mathbb E V^2/n .
$$
Both are $O(1)$ by [the incidence moment estimate](Pilot-Selectors.md#one-designation-at-a-time).
One can take $1\le k\le n^{1/5}$ blocks. For a parameter $u$
satisfying
$$
  1\le u\le \sqrt n/k^{3/2},\qquad
             u(\theta/\sqrt k+\zeta/k)\le C                      \tag{1}
$$
with fixed $C$, the same selectors satisfy
$$
 \begin{aligned}
     \mathbb E|S|&\ll u\sqrt{kn},\qquad
     \mathbb E|I\setminus S|\ll \sqrt n/k+ u^{2/3}\log(2n),\\
     H(G\mid\text{exterior and pilot input bits})
                             &\ll u^{2/3}\log(2n),\\
     \mathbb E\sum_{i\in B\setminus I} a_i
                &\ll \frac{\sqrt n}{k^{3/2}u^{1/3}}\log(2n).
 \end{aligned}                                                   \tag{2}
$$
The message is a list of error bits at pilots. The expected
number of nonpilot directions in $B$ with a missing moving
change and a change of this message is $O(u\theta/\sqrt k)$.

For example $u=\sqrt k$ always works. With a single block
and $\theta+\zeta\ll n^{-\eta}$ for $0<\eta\le 1/2$, one can
use $u=n^\eta$. This covers all but
$O(n^{1/2-\eta/3}\log(2n))$ of the unclean incidence in mean,
using $O(n^{1/2+\eta})$ pilot directions and a further message
of entropy $O(n^{2\eta/3}\log(2n))$. For $\eta>0$ the choice
of any smaller positive exponent is also available.
These conclusions concern the selector. The boundary costs
of [coding conditioned on this advice](Advice-Cells.md)
are a separate issue.

## Only two kinds of squares

Use the random pilot list and a single designation index
as in [the earlier proof](Pilot-Selectors.md#one-designation-at-a-time).
Let $p=u k^{3/2}/\sqrt n$. With $h(p)$ the entropy of sampled
errors given exterior and pilot input bits, we prove
$$
       h(p)\ll \log(2n)
         \big(1+(u+u^2\theta/\sqrt k+u^2\zeta/k)^{2/3}\big).
                                                                    \tag{3}
$$

All pilot input bits are fixed and the cube varies only in
$B\setminus S$. In this proof call a step bad exactly when
there is a missing change on the moving designations. Thus
a step with persistent errors but all moving designations
changing is good. A good step changes at most one pilot
error. A square of good steps traces stays and reversals:
otherwise four alternating changes of two different pilot
bits, together with the changes of all moving designations,
give both full diagonals of length $4s+2$, impossible by
[the extra neighbor](Complete-Fold.md#the-last-square).
Indeed on each step the pilot change uses the only
nonmoving slot, so no other designation can change.
The single and ordered-pair group estimates for good moves
apply in this convention, as in
[the hidden error proof](Free-Squares.md#good-and-bad-edges).

A bad step changing a pilot must be counted in $V$. Its
expected total incidence cost is $O(p\mathbb E V/k^2)$ by
requiring two distinct block directions, one a pilot. This
also gives the claimed count of bad changes of message.
The good incidence cost remains $O(p\sqrt n/k^{3/2})$.
Here and below we use the
[assignment and partition conventions](Pilot-Selectors.md#flow-costs).

Take any projected square with nonzero circulation in some
graph edge. There are at least three active steps, meaning
changes of the projected pattern, and at least one active
bad step. Indeed if no bad step were active, either the square
is good or there is a closed walk of at most three single-bit
steps. Neither can contribute.

1. When two adjacent bad steps are active, count at their
   common corner. A nonzero circulation requires two distinct
   pilot witnesses among the at most $O(1)$ bits changed on
   the square. Both pilot owners are distinct from both
   varying directions. This costs
   $O(p^2\mathbb E V^2/k^4)$ by the four-direction count.
2. Otherwise charge at a corner with an active bad $i$ and
   active good $j$. Use distinct pilot witnesses on the two
   steps. If this were impossible, both would change just
   the same single bit and the walk would cancel. When the
   parallel $j$ at $x^i$ is good, use the ordered-pair
   grouping at $x,x^i$. If the parallel $j$ is bad it is
   **inactive**, so the two projected values on that step
   agree. In this case group $j$ simply by its single
   reading at $x$. The entire projected square for fixed
   $i,x$ in this second group is determined by the reading
   and the pilot sample, even though the raw value at
   $x^{ij}$ may vary with $j$. Requiring inactivity only
   discards members of the group for each sample.

   For either kind, the sum of square roots of group
   sizes is $O(\sqrt n)$ off the usual exponential
   exception. Each group of size $v$ costs at most
   $O((p^2/k^3)\sqrt{v/k})$ since $i$ and the two pilot
   owners must belong to the block before including eligible
   $j$. The total is $O(p^2\sqrt n\,\mathbb E V/k^{7/2})$.

By [the rare-pattern bound](Sampled-Entropy.md#rare-patterns-force-mass-on-rare-edges)
these incidence and square costs give (3), including a
polynomial bound on the exponential exception. In particular
the adjacent-step term involves $V^2$, with no factor from
bad steps that do not transfer to other designations.

## Flipped ends

Apply [the conditional predictor argument](Pilot-Selectors.md#from-information-to-a-selector)
using (3). The missed error at the starting end is bounded
in expectation by $h(p)/p$. For the flipped end compare
the selections when $x$ and $x^i$ have the same message,
using uniformity of $x^i$. When their messages differ but
the step is good, the error at the flipped end equals the
error at the starting end and is bounded using that end's
estimate again. The remaining cost is at most a constant
times the number of bad steps changing the message, of
expectation $O(u\theta/\sqrt k)=O(1)$ by (1).
Since $u^{2/3}/p\ge1$, this proves the last inequality of
(2). The other estimates follow from the same conditional
predictor argument and summation over the $2s$ indices.
