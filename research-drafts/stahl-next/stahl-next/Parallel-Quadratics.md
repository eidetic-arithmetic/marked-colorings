# Quadratic interactions among directions with the same label

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## A three-bit theorem

On one perfect matching of $2m$ points give each direction
a label $v_i\in\mathbb F_2^3$. Write $x_v$ for the list
of bits of label $v$. Let a binary antipodal point cubic
on the middle layer have transversal color
$$
              h(x)=\phi\left(\sum_i v_i x_i\right)
                        +\sum_v q_v(x_v),                     \tag{1}
$$
where $\phi$ is arbitrary and the $q_v$ are arbitrary
quadratics. **There is a one-change geodesic to a complement.**
For spanning labels and a genuine cubic $\phi$, the only
off-cube hypothesis needed is quadraticity on the pair-count
sections on the zero-label directions together with at most
two other directions, holding the other pairs at singletons.
In particular with no zero labels, the colors off the matching
cube can be arbitrary.

This extends the
[three-bit walk](Three-Bit-Syndrome.md#closed-walks-on-eight-states)
from linear terms to independent quadratic interactions
within every label, with no limit on the multiplicities.
The device for scheduling a quadratic works for any number
of labels.

## Choosing the time and the starting parity

Let $q$ be a quadratic on $l\ge1$ bits with connected interaction
graph and constant complement difference $p$. A path using all
bits once can be taken with the following prescriptions
**simultaneously**.

* The parity of the starting bits is arbitrary.
* If $p=0$ all flips preserve color. If $p=1$ a specified
  bit is the only change, at any specified position in time.

Indeed the [quadratic order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
gives the required change vector, since every vertex degree
is even by constant complement difference. Rotating the
order, appending the removed prefix complemented, preserves
the changes at each bit. Put the changing bit at the
specified position. When $p=0$ one rotation by a step can
toggle the initial parity. When $p=1$ and $l$ is odd,
complementing the whole path changes the initial parity.
For $p=1$ and $l$ even reverse the path. The starting parity
is unchanged, but the change moves from position $j$ to
$l+1-j$. Rotate it back to position $j$. This takes an
odd number of rotations by one step, toggling the starting
parity as required.

For $p=1$ there is a second flexibility when the specified
bit is used **first**. With every other initial bit fixed
one may start this bit either way. In fact reverse and
complement the monochromatic suffix. Its initial choices
on all other bits are unchanged, and its initial choice on
the used bit has been reversed. Prepending the flip of this
bit gives a one-change path since the two ends have opposite
colors. The suffix order can depend on the choice.

## A general reduction for interleaved orders

Consider any coloring of the form
$$
                F(z)+\sum_B q_B(x_B),\qquad
                z_v=\sum_{i:v_i=v}x_i,                        \tag{2}
$$
with arbitrary $F$, where each nonempty block $B$ has one
label and $q_B$ has connected interaction graph and constant
complement difference $p_B$. Associate to each block a list
of $|B|$ steps of its label, one charged if $p_B=1$ and
all others free. Start at any prescribed vector of label
parities $z$ on the labels present. Order these lists in any
way, with arbitrary interleaving and arbitrary position
of each charged step. A step of label $v$ updates $z_v$
by one. Its cost is the change of $F$ plus its charge bit,
computed in $\mathbb F_2$.

**Every such sequence of costs is realized by an ordinary
path on the original bits.** Assign starting parities to
the blocks summing to the required values for each label
and use the preceding lemma separately in each block.
Now interleave the resulting orders. Other blocks have
no effect on an individual quadratic, so all the costs
hold simultaneously.

There is a finite reduction when looking for sequences
with at most one change. For each combination of label
and charge leave its multiplicity unchanged up to three,
and replace larger even multiplicities by two and larger
odd ones by three. A successful sequence on these lists
suffices. Every shortened type has a zero-cost step since
at least two copies remain. Replace such a step by three
of its type. The three traverse the same edge of $z$ in
alternating directions, each at zero cost. Repetition
restores all multiplicities. The lists can be assigned to
the blocks after restoring the multiplicities, since the
positions of the charged steps are unrestricted.

## Applying the walk

For (1), if the labels do not span or $\phi$ is quadratic,
use the [matching theorem](Matching-Sections.md#the-theorem)
and the cubic coefficient test. Otherwise absorb affine
terms into the $q_v$ and write the first summand as
$[\sum_i v_i x_i=s_*]$, as in the
[three-bit result](Three-Bit-Syndrome.md#the-result).
The label sum $\sum_i v_i$ must be zero. Indeed the
complement difference of the quadratic terms is affine,
while for any nonzero translation of the three-space the
difference of the indicator has support two. Its pullback
under the surjective label map has density one quarter,
impossible for an affine function.

Consequently the sum of the quadratics has constant
complement difference one. Split each quadratic on its
graph components. Each component has constant complement
difference by independent variation. Let $p_0$ be the
total complement difference on the zero-label bits.

For the nonzero labels make the charged and free lists
above. All eight states
$$
                          s=\sum_i v_i x_i+s_*
$$
are available by choosing initial label parities. If
$p_0=1$, **toggle the charge of one step** of our choice.
The number of charged steps is now odd in both cases.
Take the multiset parities of the charged labels and the
free labels separately, obtaining sets $C,U$. Their xors
agree by zero total label sum. In case a toggle was needed,
choose its label to avoid the exception
$$
               C=\mathbb F_2^3-\{0\},\qquad U=\varnothing .
$$
This is possible since toggles on different labels produce
different $C$.

Outside the exception use the
[walk lemma and pair restorations](Three-Bit-Syndrome.md#closed-walks-on-eight-states)
to order all steps with one change. Realize this order
on the original bits using the **original** charges in the
scheduling lemma. For $p_0=0$ the actual costs agree, and
the zero-label pairs can be crossed beforehand with no
change by the matching theorem. For $p_0=1$ the costs
agree except at the toggled step. There take the actual
pair of that step and all zero-label pairs together. On
this block the complement difference is the original
step cost plus one, exactly the prescribed cost. The
matching theorem gives a crossing with that many changes.
Orient it by reversal to start with the required choice
on the pair of the toggled step. Hold the zero-label choices
fixed before and after the crossing at its respective ends.
Their values do not affect any cost outside the block.

## The exceptional lists

Here $p_0=0$. Choose two charged steps of distinct labels
$A,B$ and put them first. They come from different
components, each with complement difference one. In each
of these components schedule the change first, at a
specified bit. Use the second flexibility of the scheduling
lemma to have both initial orientations available at
these bits, with the other choices fixed.

In the other components prescribe starting parities so
that the state lies outside the plane spanned by $A,B$.
There is a charged component of every other nonzero label,
so this is possible irrespective of the two initial
orientations. We must settle the other initial choices
before crossing the square, since colors off the cube
could depend on those choices. We do this without needing
to know which diagonal will be available.

In each label other than $A,B$, choose one charged component
to supply the single unpaired charged step of that label.
All other charged steps of these labels can be paired.
The same holds for the charges left over at $A,B$. All
free steps pair within their labels. Schedule every
component with its charged step **first**, including the
two already chosen.

The square of the two specified bits with other bits
at these initial choices is checkerboard. The indicator
stays zero and each of these bits changes its own quadratic.
Take these two actual pairs and all zero-label pairs
together. Complementary transversals of this block have
equal colors since $p_0=0$. The matching theorem gives
a monochromatic crossing between two such transversals.
Write $S$ for its terminal state. By reversal we have
the choice between two states differing by $A+B$. Keep
the terminal zero-label bits fixed afterwards.

From $S$ take the five unpaired charges in order
$$
                      S,\quad A+B,\quad S+A,
                      \quad S+B,\quad S+A+B.
$$
Starting at $S$ this has just one change. Insert all
paired charges at the first visit to zero. Each of these
two-step excursions costs zero. All components have now
had their charged step by the end of the displayed walk.

The final state is $E=S+A+B$, which is nonzero. If free
steps have only one label, choose the orientation of the
mixed crossing so that $E$ differs from that label. This
is possible because the two candidate values of $E$
differ by $A+B$. The free pairs then all fit at $E$.
If free steps have at least two labels, take any orientation.
At $E$ insert all pairs of label different from $E$.
At the intermediate state of one such excursion insert
all pairs of label $E$. Every free step avoids zero.

Since the remaining steps of each component after its
charge are free and all have its label, they can be
interleaved as prescribed while respecting the fixed
component orders. For the two components supplying the
square the choice of suffix order follows its selected
orientations. This completes the path.

## Unboundedly many independent three-bit blocks

In a binary antipodal point cubic, suppose the color on one
matching is a sum of functions on disjoint groups of its
directions. Allow a quadratic group of arbitrary size and
arbitrarily many groups of form (1), each with its own labels,
function and internal quadratics. Assume within each such
group **each nonzero label occurs an even number of times**.
Then there is a one-change geodesic to a complement, with
no bound on the total number of independent linear forms.

Transfer all zero-label directions to the quadratic group.
Every remaining group has constant complement difference by
independent variation. Groups with nonspanning labels or
degree at most two can also join the quadratic group. In
the others use the normalization to the indicator plus the
quadratics as before.

In every such group there is an ordinary path with exactly
its complement difference in changes. Indeed now $C=U$.
For odd $|C|$ the walk lemma already applies. For even
$|C|$ the same recursion in the
[walk lemma](Three-Bit-Syndrome.md#closed-walks-on-eight-states)
gives a zero-change walk whenever $C$ is nonempty. The
additional check using its notation is

~~~python
assert all(walk(C, C, 0, 0) for C in sets if C and len(C) % 2 == 0)
~~~

Restore pairs as in that lemma. For $C=U=\varnothing$
with charged steps present, start at zero and insert a
charged pair first, then use the same restoration. If all
steps are free, start at a nonzero state different from
some available label and insert a pair of that label.
This visits two nonzero states, so all other free pairs fit.
The scheduling lemma realizes the walks.

Split the quadratic group on its connected components and
use the order lemma there. In each group of complement
difference one put the sole change last by rotation, leaving
that actual bit as a marker. The monochromatic prefix can
end with either orientation of the marker and the same
other terminal bits, by reversal and complementation in
the group. Execute all these prefixes and the groups of
difference zero. On the markers the transversals are
checkerboard of odd dimension, and there is no cubic term
since at most one marker per group remains. By the cubic
coefficient test and matching theorem we can cross them
with one change, choosing the prefixes to meet the start.
