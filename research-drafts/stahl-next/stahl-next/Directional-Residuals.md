# An extra saving in the rare direction of a repeated change

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Application](Full-Log-Range.md) · [Masked matching arrays](Masked-Speeds.md#the-square-estimate)

## Setup

Use the restriction and parity grouping in
[the two-thirds argument](Two-Thirds-Range.md#a-list-of-square-root-size),
allowing instead any $\rho\le\epsilon=o(1)$ with
$$
 \begin{aligned}
 L&=\log n,\qquad \rho=L^{-1/2},\qquad l=\log(1/\rho),\\
 K&=\lceil40l\rceil,\qquad
      \Lambda=K\log l/\epsilon\le\rho^{-1},\qquad p=\Lambda/\sqrt n,\\
 t&=\rho^2 l^2,\qquad v=1-t,\qquad h=\exp(-l^{3/2}).
 \end{aligned}
$$
Suppose $\Delta\ge 10\epsilon\sqrt n$. Nothing in the grouping
or [the masked estimates](Two-Thirds-Range.md#scales-for-the-masked-estimates)
up to (3) there changes. Hold the slot allocation fixed.
Write $\mathcal S$ for quantities bounded by $O_A(L^{-A})$
for **every** fixed $A>0$, and call such bounds negligible.
A polynomial in $L$ times a negligible quantity is negligible.

Use $\mathcal D_i=(I-\operatorname{flip}_i)/2$,
$\mathcal L=\sum_i\mathcal D_i$ and $\delta=-2\mathcal D$
componentwise. For an array on the matching cube let
$$
             N_q(Y)=\|\mathbb E_H|Y|_2\|_{L^q},
$$
with outside variables the matching, uniform corner and,
when used, independent uniform anchor $o$ on this cube.
Here $H$ includes sampling and thresholds. All noise
operations fix the matching, anchor and sample. A matrix
on squares has zero diagonal. For an assignment matrix $C$
write $C_{i\bullet}$ for its row, $C_{\bullet i}$ for its
column, and
$$
        \mathcal R(C)_i=|C_{\bullet i}|_2 .
$$
Transposing a matrix interchanges the roles of choices of
the output index $i$. Entrywise absolute values are denoted
by $|C|$. All estimates hold on either of the two sheets
$x,-x$ of the matching cube.

## Four kinds of square assignments

For a bounded antisymmetric reading $a$ on steps of a sublist
of slots, put $A_{ij}=\mathcal D_i a_j-\mathcal D_j a_i$.
As in [the square estimate](Masked-Speeds.md#the-square-estimate)
write $A_{ij}=\mathcal D_i\mathcal D_j C_{ij}$ using one
assigned corner per square. The two ordered entries are taken
with opposite signs. The following estimates for assignments
apply also to any bounded charge on non-tree squares, and to
any subcollection. Use these four classes.

1. **Markers.** Keep the first class of (14) there. For this
   class $N_2(C)\in\mathcal S$, with an incident marker at
   its assigned corner.
2. **Persistent.** Keep the last class of (14). At all four
   corners the two parallel $i$ steps are bad and both $j$
   steps are good. We have
   $$
     N_2(C)\ll\Lambda^2\rho,\qquad
     N_2(Q_v\mathcal R(C^{g,b}))\in\mathcal S,                 \tag{1}
   $$
   where $C^{g,b}$ keeps the entries $C_{ji}$ with good first
   index $j$ and bad second index $i$. Moreover the natural
   half circulation of this class satisfies
   $$
       \left\|\mathbb E_H
         \sum_{i\ {\rm bad}}\left(\sum_{j\ {\rm good}}
                               |A_{ij}|^2\right)^{1/2}
                       \right\|_2\ll\Lambda^2\rho .             \tag{2}
   $$
3. **Two bad directions.** We can assign at a corner where
   both directions are bad. For this class
   $$
      N_1(C)+N_1(A)\ll\Lambda^2\rho^2,\qquad
      N_2(C)+N_2(A)\ll\Lambda\rho,\qquad
      N_2(Q_v\mathcal R(C))\in\mathcal S.                      \tag{3}
   $$
4. **Small remainder.** We have $N_2(C)\in\mathcal S$.

Here and below all readings and bounded charges have absolute
bounds by a fixed constant. To verify (1), observe that in
[(16) of the masking proof](Masked-Speeds.md#smoothing-the-persistent-assignment)
one already takes the norm in $j$ **before** noise on the
right, by the triangle inequality. The same proof therefore
controls the displayed row of norms, with the second norm taken
as in [(3) of the grouping proof](Two-Thirds-Range.md#scales-for-the-masked-estimates).
For (2) use the [natural estimate](Masked-Speeds.md#assignments-and-natural-norms)
for the persistent class. At fixed bad $i$ the expected norm
over $j$ is at most $C p^2\sqrt n (d_i+1)$ outside the
simultaneous exchange array exception. Indeed when the bad
step is active, use distinct raw witnesses for it and a good
neighbor at one endpoint. When only the incident good step
is active, use the ordered pair of good changes on the two
parallel steps if distinct, or otherwise a distinct sampled
raw change on the incident bad step by closure. Summing first
over bad $i$ costs $O(p^2\sqrt n(B+T))$, with $B$ the sum
of $d_i$ on bad edges, $T=\sum_i t_i$ counting moving error
changes. Both have second norm $O(\rho\sqrt n)$. Polynomial
bounds absorb the exceptional vertices.

In the remaining class of (14) in the masking proof, take
as two bad directions the cases of adjacent active bad steps,
or a bad-good assignment at $x$ with $i$ bad and the step
$j$ at $x^i$ bad. In the latter case assign now at $x^i$.
Their expected **count**, averaged over corners, is
$O(p^2\mathbb E(B^2+BT))$ by
[the two counts for repeated changes](Persistent-Changes.md#which-sampled-squares-can-contribute).
This estimate is unchanged, up to a factor four, on counting at
all natural corners. It proves the first two bounds of (3) by
the count bound and Jensen respectively.

For the last bound of (3), let $I$ be the directions with
$\mu_i>n^{-c}$ in [(5) of the masking proof](Masked-Speeds.md#rare-directions-on-the-matching-cube),
so $I$ depends only on the matching. Then
$$
                  \left\|\sum_{i\in I}t_i\right\|_2
                                  =O(n^{1/2-c_1})              \tag{4}
$$
for some $c_1>0$. Indeed that proof bounds the mean of
$U_I=\sum_{i\in I}u_i$, with $u_i$ the errors owned in pair
$i$, by $O(n^{1/2-c})$, since it counts the outgoing terms
before using the moving changes. Interpolating with the
fourth moment of $U$ gives a power saving in second norm.
The [incoming discrepancy calculation](Adaptive-Slices.md#the-second-moment-on-moving-directions)
restricted to $i,j\in I$ bounds the second moment of
$\sum_{i\in I}u_i(x^i)$ by $O(1+\mathbb E U_I^2)$.
Indeed the bad column sums there are restricted to $I$,
the sum of $\mathbb E t_i^2$ over $I$ is $O(\mathbb E U_I^2)$,
and the mutual good arrows can still be counted on all pairs.
This proves (4).

Thus in the count for (3) the part at assigned corners with
one index in $I$ is negligible, using Cauchy–Schwarz with
(4) and $d_i\le2t_i$ on bad steps. This gives negligible
second norm as well by Jensen. For other indices and fixed
matching and sample the scalar $\mathcal R(C)_i$ is supported
on the bad event of direction $i$, of probability at most
$n^{-c}$. Cube hypercontractivity and Hölder give
$$
      \|Q_v f\|_2^2\le\|f\|_{1+v^2}^2
                 \le \exp(-c' tL)\|f\|_2^2                    \tag{5}
$$
for such a function. Sum over $i$ and integrate over the
sample and matching. The original expected sum of squares is
bounded by the count already proved and $tL=l^2$. This proves
(3).

The small remainder consists of the hidden change exception,
the exceptional bad incidences of the score construction and
the exchange array exceptions. Its first norm is negligible by
the estimates in [the assignments](Masked-Speeds.md#assignments-and-natural-norms),
namely $O(p^2\sqrt n+p^2n h^{1/2})$ plus the exponential
exception. For its second norm, each assignment still has
adjacent distinct raw witnesses, bad and good respectively.
The conditional mean norm has fourth norm polynomial in $L$.
Indeed split labels into two random groups as in (13) of the
masking proof, bounding by the product of the two independent
conditional mean activation norms, up to a constant. These are
bounded by $\sqrt{pB}$ and $p K_0$, respectively, where $K_0$
is the good sum of square roots of multiplicities.
Use the second norm of $B$ and the good exchange array bound
off the exponential exception, with trivial bounds on the latter.
Interpolation now gives negligible second norm.

## Two operator estimates

Define
$$
      \mathcal B(C)_j=\sum_i\mathcal D_i\mathcal L^{-1} C_{ij}.
$$
This operator has bounded norm on $N_1,N_2$ by
[conditional Bessel](Free-Squares.md#a-directional-cofill-with-two-norms).
Two refinements will be useful.

First, integrating over $q\le v^2$ in
$\int_0^1\sum_i\mathcal D_i Q_q C_{ij}\,dq/q$ costs at most
$C N_a(Q_v |C|)$ for $a=1,2$. This follows by factoring
$Q_q=Q_{q/v}Q_v$. With a further $\mathcal D_j$ applied to
each component the cost is $O(l)N_a(Q_v |C|)$ by the
[two Bessel estimates](Half-Log-Range.md#recovering-gradients-from-the-smoothed-assignment).
For $q>v^2$ and no further derivative the cost is
$O(\sqrt t)N_a(C)$. If each input row is summed in norm,
one can instead use the estimate
$$
       O(t)\left\|\mathbb E_H\sum_i |C_{i\bullet}|_2\right\|_a   \tag{6}
$$
without the further derivative. Indeed each $\mathcal D_i Q_q$
is a difference of two averaging operators divided by two.
For $a=2$, to justify summing the norms inside the outer
average one must also control the flipped inputs. We use (6)
at $a=1$, where uniformity suffices, and at $a=2$ only when
$|C_{i\bullet}(x^i)|_2=|C_{i\bullet}(x)|_2$ for every $i$.

Second, if $N_a(C)$ is polynomial in $L$ and
$N_a(Q_v\mathcal R(C))$ is negligible, then
$$
                 N_a(Q_v|\mathcal B(C)|)\in\mathcal S           \tag{7}
$$
for $a=1$ or $2$ under the respective hypotheses.
The statement remains true with $\mathcal D_j$ applied to
the output $j$ **before** taking absolute values, provided
$N_a(C)$ is still polynomial in $L$.

Here is the proof. The interval $q>1-n^{-8}$ contributes
$O(n^{-4})N_a(C)$ before the extra derivative by conditional
Bessel. After $Q_v$ and absolute values, an extra flip of
output $j$ costs at most $2/t$ entrywise by the ratio of
neighboring noise kernels. For the rest of the integral use
the [noise differentiation identity](Free-Squares.md#a-directional-cofill-with-two-norms).
At fixed noisy input $y$ the variables
$\xi_i=(x_i y_i-q)/\sqrt{1-q^2}$ are independent centered.
For each column $j$ the scalar sum $\sum_i\xi_i C_{ij}(y)$
has absolute value at most
$C_0\sqrt{L/(1-q^2)}\,\mathcal R(C)_j(y)$ except on an event
of conditional probability at most $n^{-40}$, by the
exponential tail bound for independent bounded variables.
This applies given all external variables including $H$ and
$o$. On the exception the trivial factor is
$2\sqrt{n/(1-q^2)}$. After including $1/\sqrt{1-q^2}$ from
the differentiation formula and taking conditional expectation
given $x$, the exceptional part costs
$O(n^{-10})N_a(C)/(1-q^2)$ in norm per $dq$. Indeed use a
union bound in $j$, Jensen from $x$ to $(x,y)$, then move the
sample mean outside $L^a(x\mid y)$ by Minkowski and apply
the conditional probability bound. Integrating costs only
$O(L)$ times this numerator. The main absolute contribution
is bounded entrywise by
$$
            C_0\sqrt L\int_0^{1-n^{-8}}
                       Q_q\mathcal R(C)\,\frac{dq}{1-q^2}.
$$
After $Q_v$ this costs $O(L^{3/2})N_a(Q_v\mathcal R(C))$
by contraction. Again the additional output flip costs only
$2/t$. This proves (7).

## The split residual

Let $P_a$ be the anchored potential of $a$ as in
[the gradient calculation](Half-Log-Range.md#recovering-gradients-from-the-smoothed-assignment).
Then $R_a=\delta P_a-a$ splits as $R_a=r_a+u_a$ with
$$
 \begin{aligned}
 N_2(r_a)&\ll\Lambda^2\rho^2 l,
     & N_2(Q_v|r_a|)&\in\mathcal S,\\
 N_1(u_a)&\ll\Lambda^2\rho^3 l^2,
     & N_2(u_a)&\ll\Lambda^2\rho^2 l^2.                        \tag{8}
 \end{aligned}
$$
The part $r_a$ is the contribution to the component with
**bad index** from the persistent class. It need not be
supported just on bad edges after the operator is applied.

Indeed the residual up to sign has components
$$
   \mathcal B(A)_j=\mathcal D_j\mathcal B(C)_j .
$$
For the marker class and the small remainder use the second
formula for $q\le 1-n^{-8}$ at cost $O(L)N_2(C)$ by two
Bessel estimates. For the final interval use the first formula,
at cost $O(n^{-4})N_2(A)$, negligible since $|A|_2=O(n)$.
For the other classes the integral over $q\le v^2$ is negligible
in second norm by (1),(3) and the first operator estimate.
Indeed the norm of $Q_v|C|$ is bounded by taking the norm
in the good index before applying noise in (1), with the same
bound for the transpose.

For two bad directions, on the short remaining integral use
the ordinary $\sqrt t$ bound with (3) at the natural corners
for each norm. For the persistent class, on the good output
index use (6) with the natural $A$ and (2), since a flip of
the input index changes just the sign of the corresponding
matrix row. On the bad output index use the ordinary $\sqrt t$
bound with (2), and for the smoothed absolute value apply
(7) to $C^{g,b}$ with the extra derivative on the output.
This proves (8).

## Strong sample moments of potentials

For later multiplication through noise, we prove that
$P_a=P_a^*+P_a^{\rm err}$ with
$$
 \left\|(\mathbb E_H|P_a^*|^2)^{1/2}\right\|_4
               \le L^{O(1)},\qquad N_2(P_a^{\rm err})\in\mathcal S.
                                                                    \tag{9}
$$
The square inside the sample average is important. A single
sampled label can activate order $n$ directions. To avoid that
cost we integrate the steps in any one slot exactly, and
choose the slot using the largest contribution at the point
of evaluation.

Write $\mathcal P a=-\tfrac12\mathcal L^{-1}
\sum_i\mathcal D_i a_i$ for the unanchored potential.
For each of the $K$ slots $j$, there is a function $\phi_j$
of pattern of magnitude at most one whose increment agrees
with $a$ on every step changing only slot $j$. Set it to
zero on patterns with bit zero there, and otherwise equal to
the reading from the corresponding bit-zero pattern. If a slot
is unused we can take the zero function. Thus
$\mathcal P a$ differs by at most two from
$\mathcal P(a-\delta\phi_j)$, since
$\mathcal P\delta\phi_j=\phi_j-\mathbb E_x\phi_j$ on the cube.

Define the positive operator
$$
        \mathcal M f=C_3\sqrt L\int_0^{1-n^{-8}}
                                    Q_q f\,\frac{dq}{1-q^2}
$$
with a sufficiently large absolute $C_3$. On each
$a-\delta\phi_j$ the proof of (7) for a single column,
before applying $Q_v$, bounds the absolute unanchored
potential by
$$
               \mathcal M |a-\delta\phi_j|_2+E_j .
$$
Here $N_2(E_j)\in\mathcal S$, uniformly, using the trivial
input bound $3\sqrt n$ on the final interval and exceptional
terms in that proof. The operator $\mathcal M$ has norm
$O(L^{3/2})$ on each ordinary $L^b$, $b\ge1$, also on the
mixed norms by Minkowski.

Use the good multiplicity square roots $g_d$ of
[(7) of the masking proof](Masked-Speeds.md#scores-for-masking-labels)
and write $G_d=\mathcal M g_d$. They satisfy
$\sum_d G_d\ll L^{3/2}\sqrt n$ pointwise. For each $x$ and
sample choose a sampled label $d_*$ in the sublist maximizing
$G_d(x)$ and use its slot $j$. If none is sampled the reading
vanishes. On good steps without markers, every nonzero
remainder reading must be witnessed by a sampled raw label
other than $d_*$. Thus
$$
 |\mathcal P a|\le
       2+3\sum_{d\ {\rm sampled},\,d\ne d_*}G_d
              +3\mathcal M J_b+E,                              \tag{10}
$$
where the sum uses the sublist and $J_b$ is the Euclidean
norm of indicators of bad directions with a sampled raw
change. We have $N_2(E)\in\mathcal S$. Indeed include the
sum of the $E_j$ and apply $\mathcal M$ to three times the
norm of marker indicators and to $3\sqrt n$ times the
indicator of exceptional vertices in the good multiplicity
bound. This is negligible by the marker estimate and the
exponential exception. The choice of slot varies only in
the pointwise bound, after applying each operator with a
fixed slot.

For any list of nonnegative numbers, the square of the sum
excluding a maximum is bounded by the sum of products over
ordered distinct pairs from the whole list. This follows
since the sum of the remaining squares is at most the maximum
times the remaining sum. Thus the conditional second moment
of the sum in (10) is at most $p^2(\sum_d G_d)^2$, polynomial
in $L$. Also
$$
          (\mathbb E_H|\mathcal M J_b|^2)^{1/2}
                          \le\mathcal M\sqrt{pB}
$$
by Minkowski and the expected number of bad activations.
The right side has fourth norm polynomial in $L$ by the
second norm of $B$. Use (10) at the given point and anchor
and add the two absolute majorants. Split the anchored potential proportionally
to the main and error terms of this sum. This proves (9)
with $|P_a^*|\le |P_a|$ pointwise.

In particular for each fixed $A_0>0$ we may write
$$
  P_a=P_{\rm low}+P_{\rm tail},\qquad
  \sup_x(\mathbb E_H |P_{\rm low}|^2)^{1/2}\le L^{C(A_0)},
       \qquad N_2(P_{\rm tail})\ll_{A_0}L^{-A_0},              \tag{11}
$$
where the supremum also includes matching and anchor. Cut
$P_a^*$ at a sufficiently high polynomial threshold for its
conditional second norm and use the fourth moment in (9).
Both parts can use only the sample of the original sublist.

### Multiplying a smoothed row

If a matrix $C$ of an independent sublist has $N_2(C)$
polynomial in $L$ and $N_1(Q_v\mathcal R(C))\in\mathcal S$,
then
$$
               N_1(Q_v\mathcal R(P_a C))\in\mathcal S .        \tag{12}
$$
Indeed in (11) the tail has arbitrarily small cost by
contraction and the product of second norms, since the
samples are independent given the outer variables. For the
low part take the second moment over the sample of $a$
at fixed outer variables and sample of $C$. For each
component separately, move this second norm inside the
positive noise average by Minkowski. The resulting bound
is the corresponding component of $Q_v\mathcal R(C)$ times
$L^{C(A_0)}$. Square and sum, then take the square root to
bound the desired conditional mean norm. For each desired
power choose $A_0$ first, then use negligibility on the
low part. This proves (12), also with a vector in place
of the matrix and entrywise absolute values in place of
column norms.
