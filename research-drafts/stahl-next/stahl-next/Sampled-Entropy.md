# Entropy from flows on the sampled image

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Block refreshment](Block-Refreshment.md) · [Flows on corrected values](Palette-Flows.md) · [Directional cofill](Free-Squares.md)

## A coding estimate with unclean steps

Let $Z$ be a list of $N\ge1$ bits on a $d$-cube, $d\ge1$. Assume no edge
changes more than $b$ bits. Mark some edges unclean. Every other
edge changes at most one bit, and every square with no unclean
side traces stays and immediate reversals in the image graph.
The constants below can depend on $b$.

Here are the local quantities entering the estimate. At $x$
let $U(x)$ count the incident unclean directions. Group its
clean directions by the name of the changed bit, allowing a
blank. Write $K(x)$ for the sum of square roots of the group
sizes. For an unclean direction $i$ at $x$ consider directions
$j$ clean at both $x$ and $x^i$. Group these by the **ordered
pair** of their readings at $x,x^i$, using the same names and
blank as above. Write $K_i(x)$ for the sum of square roots of
these group sizes. Put
$$
       A=\mathbb E(U+K),\qquad
       B=\mathbb E\left(U^2+\sum_{i\ {\rm unclean}} K_i\right).
$$

Retain bits independently with probability $0<p\le1$ in a
list $S$. For a uniform input $X$, write $h(S)$ for the Shannon
entropy in nats of $Z_S(X)$ with the list fixed. Then
$$
     \boxed{\mathbb E_S h(S)
       \ll \log(2N+2d)+
         (pA+p^2B)^{2/3}\log(2N+2d).}                   \tag{1}
$$
One can encode $Z$ using some fixed list, with entropy at
most three times the right side including its implicit constant,
and mean Hamming error bounded by the same quantity divided
by $p$.

In particular if $A\ll\sqrt d$, $B\ll M\sqrt d$ with
$1\le M\le\sqrt d$, take $p=1/M$. The code then has
$$
 \begin{aligned}
     \text{entropy}&\ll (d/M^2)^{1/3}\log(2N+2d),\\
     \text{mean error}&\ll (d M)^{1/3}\log(2N+2d).
 \end{aligned}                                                   \tag{2}
$$
This allows many unclean steps. It falls short of the
[target estimate for the block argument](Block-Refreshment.md#the-target-coding-estimate),
which asks for a better power of $M/\sqrt d$ in the error.

To apply the estimate to a corrected list $(f-g)/2$ as there,
encode each coordinate taking values in $\{-1,0,1\}$ by the
two indicators of $1$ and $-1$. A coordinate with no
designation uses just its original bit. This realizes the
sum distance exactly as Hamming distance. Mark the edges with
$a_i>0$ unclean, so the stated hypotheses hold with $b=1+8s$.
This application uses only fixed $s$ for uniform constants.

## A small-set estimate with endpoint charges

Use $D_i=(I-\operatorname{flip}_i)/2$ and
$\mathcal L=\sum_i D_i$. We need a bound on a real function
$P$ with mean zero. If
$$
         |P(x)-P(x^i)|\le V_i(x)+V_i(x^i),\qquad V_i\ge0,
$$
then for every event $E$ of probability at most $e^{-t}$,
$t\ge1$,
$$
       \mathbb E |P|\,\mathbf 1_E
                   \ll \frac{\sqrt{\log(2d)}}{\sqrt t}
                          \mathbb E|V|_2 .                      \tag{3}
$$

To see (3), assign every edge to an endpoint with larger
$V_i$. For a set $F$ of measure $u\le1/2$, let $k(x)$ count
crossings of $F$ assigned at $x$. Then
$$
                u\sqrt{\log(e/u)}\ll\mathbb E\sqrt k.          \tag{4}
$$
Indeed use [the two-point proof](Concentrated-Owners.md#small-sets-in-the-matched-cubes)
with $\Phi(a)=a\sqrt{\log(e/a)}$. For $0\le a\le b\le1$,
the concavity gap is $O((b-a)^2/\Phi(b))$ for $b>0$.
In the two-point inequality one may thus add
$C^2(b-a)^2$ under **either** square root, leaving the other
unchanged. Indeed $\Phi$ is increasing and the gain is
smallest at the larger value. For a function on the cube,
split at one coordinate and use this inequality for the
two means. On one side the mean of the assigned absolute
differences across this split is at least half the difference
of means. Use that side, doubling $C$. Apply induction in the
two halves, moving expectations outside the Euclidean norms
by convexity. This gives
$\Phi(u)\le\mathbb E\sqrt{\mathbf 1_F+C'^2 k}$ for an
indicator and proves (4) since $\Phi(u)-u\gtrsim\Phi(u)$
on the stated range.

Center $P$ first at a median and use the positive and negative
superlevel sets. Each has measure $u\le1/2$. The part on $E$
has measure at most $\min(u,e^{-t})\ll\Phi(u)/\sqrt t$.
Integrate (4) over the levels. At $x$ the crossings from
incident edge $i$ occur on a set of levels of length at
most $2V_i(x)$ if assigned there. Split first into the two directions
from the value at $x$, giving nested intervals in each
direction. For either group the integral of the square root
of the count is at most
$$
       2\sum_{j=1}^d \big(\sqrt j-\sqrt{j-1}\big)V_j^*(x)
                 \ll \sqrt{\log(2d)}\,|V(x)|_2 ,
$$
where the entries are sorted decreasingly. Indeed the
$j$th largest length in the group is at most $2V_j^*(x)$,
and a count of at least $j$ occurs only on an interval of
that length.
The absolute median is at most the mean distance from it
since $\mathbb E P=0$. The same integration without the
event bounds this mean and $e^{-t}\ll1/\sqrt t$, proving
(3).

## Projected edge flows

Fix the sample $S$. Make a graph on the occurring patterns
$z(x)=Z_S(x)$, with an edge for every different pair joined
by a cube edge. Write $\nu$ for the distribution of $z(X)$.
Use the unit-edge [linear flows](Palette-Flows.md#a-linear-choice-of-real-flows)
$$
               P=\mathcal L^{-1}\sum_i D_i w_i,\qquad
               \partial P(x)=\delta_{z(x)}-\nu .               \tag{5}
$$
Here $w_i(x)$ is half the oriented edge from $z(x^i)$ to
$z(x)$, zero for a stay. Give the graph edges a reference
orientation to take real coefficients $P_e,w_{ie}$.
Each coefficient $P_e$ has mean zero.

We claim there are bounds $V_{ie}$ as in (3) with
$$
              \mathbb E_S\sum_e\mathbb E_x |V_{\cdot e}|_2
                          \ll pA+p^2 B .                        \tag{6}
$$
The part from $w$ itself can use both endpoints. At $x$
group clean steps by the name of the bit. In each group
the same graph edge occurs when the bit is sampled, so
the expected sum of the norms over all graph edges is at
most $pK/2$ there. Count unclean incidences individually
at cost $O(pU)$.

For each coefficient use
[the directional cofill](Free-Squares.md#a-directional-cofill-with-two-norms)
on $D_i w_{je}-D_j w_{ie}$. Its circulation cost bounds
the mean norm of a field whose difference across each
$i$-edge gives $w_{ie}-D_iP_e$. The cost is the expected
Euclidean norm over ordered direction pairs of the
circulation array kept at just one assigned corner on each
square. Thus it suffices to show that summed over $e$ and
averaged over $S$ the cost is $O(p^2B)$.

Only squares with an unclean edge can contribute, and every
square has probability $O(p^2)$ of any charge. Indeed with
fewer than two sampled bits among the at most $4b$ changed
bits there are at most two projected patterns, so the oriented
edge counts cancel. Assign a square with two adjacent unclean
sides to their common corner. Count these squares separately
at cost $O(p^2 U^2)$ there since each uses at most four graph
edges.

Otherwise assign at an endpoint $x$ of one unclean step $i$.
Both transverse steps $j$ are clean. For fixed $x,i$ and
one group in $K_i(x)$ the entire raw square, and hence the
projected square, is the same for every $j$ in the group.
Its contribution to the sum of norms on a nonzero charge is
at most a constant times the square root of the group size.
Sum using the same $O(p^2)$ probability for the whole group.
This proves (6), absorbing the factors of two in passing from
$D_i$ to differences.

## Rare patterns force mass on rare edges

Write $L=\log(2N+2d)$. For a fixed sample the graph degree
is at most $(2N)^{O(1)}$ since a step changes at most $b$
bits. Take $t\ge C L$ with $C$ large enough depending on $b$.
Choose $r=\lfloor c t/L\rfloor\ge1$ with $c>0$ sufficiently
small. Then a ball of radius $3r$ has at most $\exp(t/4)$
vertices.

Call a vertex common when it has mass at least $e^{-t}$.
The mass of vertices with $\nu(v)\le e^{-2t}$ within
distance $2r$ of any common vertex is at most $e^{-3t/4}$.
Indeed there are at most $e^t$ common vertices. For each
edge $e$, let $E_e$ be the event that $z(x)$ is farther
than $2r$ from all common vertices but within $r$ of an
endpoint of $e$. Then $\Pr(E_e)\le e^{-3t/4}$ by the same
ball bound, using the ball of radius $r+1$ around one
endpoint.

Whenever $z(x)$ is farther than $2r$ from all common vertices,
the ball of radius $r$ about it has mass at most $e^{-3t/4}$.
Testing the boundary in (5) against distance to $z(x)$
truncated at $r$ gives
$$
                \sum_e |P_e(x)|\mathbf 1_{E_e}
                                  \ge r(1-e^{-3t/4}).
$$
All edges where the test changes have an endpoint in that
ball, and the test is $1$-Lipschitz. Consequently (3) and
(6) give
$$
 \Pr_{X,S}\{-\log\nu(z(X))\ge 2t\}
        \ll e^{-3t/4}+(pA+p^2B)(L/t)^{3/2}.
$$
Use the minimum with one and integrate over $t$, bounding
the initial interval by $O(L)$. This proves (1).

## Decoding

For a fixed list $S$ use as message $Z_S(X)$ and predict
every missing bit by its conditional majority. Its expected
error is at most its conditional entropy. Averaging the
sum over missing bits over $S$ gives $(1-p)h'(p)$ where
$h(p)=\mathbb E_S h(S)$. Indeed differentiate the expectation
of the set function in each independent inclusion probability.
The resulting entropy gain is the entropy of that bit given
the retained bits other than itself. This decreases as more
bits are retained, so $h$ is concave and $h'(p)\le h(p)/p$.
Markov applied to the entropy and error gives the asserted
fixed list. In the corrected application one may also
choose a decoder in the original image at cost a factor of
two in distance, by choosing a nearest image point.
