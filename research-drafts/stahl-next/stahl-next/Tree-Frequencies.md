# Simultaneous sign changes on the same tree path

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Tree paths](Tree-Path-Counts.md#the-sharp-bound) ·
[Cyclic deletion](Cyclic-Deletion.md#a-theorem-for-arbitrary-signed-weights) ·
[Gap calculation](Tree-Visits.md#the-gap-forms)

## The theorem

Put $n=2m\ge4$, $l=2m-1$. On the middle layer of the Boolean
cube take **any finite list of antipodal signings** $h_j$.
Prescribe nonnegative integers $a_j$ with
$\sum_j a_j\le m-1$. There is a single Johnson path to a
complement whose point exchanges form a spanning tree and
on which, simultaneously,
$$
                    h_j\text{ changes at least }2a_j+1
                           \text{ times for every }j .            \tag{1}
$$
For one signing this recovers the existence of an alternating
tree. Membership of a point is one of the allowed signings,
so we can prescribe lower bounds on individual point degrees
together with the oscillations of arbitrary other signings.

In fact we have a common choice of **durations** on this path.
Give the first $l$ visits successive nonnegative durations
summing to one. Extend each sign as a step function of time
by the rule $h_j(t+1)=-h_j(t)$. The path and durations can
be chosen so that
$$
        \int_0^1 h_j(t)e^{\pi i(2k-1)t}\,dt=0
                      \qquad(1\le k\le a_j) .                   \tag{2}
$$
All of (1) still holds after erasing visits with zero duration,
counting also the change from the last surviving sign to the
negative of the first. Erasing visits cannot increase the count.

## A common zero on the time simplices

Here is the topological input. Give ordered $l$-tuples
$X_0,\ldots,X_{l-1}$ of actual middle sets the normalized
signed weights $\mu$ of the [tree projection](Tree-Retractions.md#a-uniform-projection-to-geodesics),
and zero elsewhere. Extend by $X_{i+l}=\bar X_i$.
Twisted rotation preserves the weights, and for each
shortened tuple $Y$ of $l-1$ actual sets we have
$$
       \sum_{i=1}^{l-1}(-1)^{i-1}\sum_Z
       \mu(Y_0,\ldots,Y_{i-1},Z,Y_i,\ldots,Y_{l-2})=0 .         \tag{3}
$$
This is the [one-visit calculation](Cyclic-Deletion.md#recovering-the-tree-count)
before summing over the orientations of the pairs.

Use ordered real times
$$
              t_0\le t_1\le\cdots\le t_{l-1}\le t_0+1,
                \qquad t_{i+l}=t_i+1 .
$$
Visit $X_i$ occupies $[t_i,t_{i+1})$. The section $t_0=0$
is a simplex $\Delta$ of dimension $2d$ where $d=m-1$.
We call a function or differential form compatible if it is
smooth up to the faces, is preserved by twisted rotation
of the labels and times together, and on a zero-duration
face is the same object for the tuple with that entry
deleted. For forms use tangential restrictions. It suffices
to define these objects on the supporting tuples and all
their faces and rotations.

**Any $d$ compatible complex functions $F_j$ of nonzero
frequencies have a common zero on some supporting simplex.**
Here frequency $w_j\ne0$ means that simultaneously translating
all times by $u$ multiplies $F_j$ by $e^{i w_j u}$. Fewer
functions are allowed by padding with identically zero functions.

We use the [compatible connections and curvature calculation
of OpenAI](https://github.com/openai/math/blob/main/preprints/The-l1-Bass-Conjecture-for-Discrete-Groups-October-5-2026/build/sections/03-cyclic.tex#L68-L176).
The change of hypothesis here is essential. We have only
alternating cancellation (3), so we check the boundary
term directly.

For a compatible real one-form $\alpha$ invariant under
time translation with $\alpha(V)=1$ on the translation
field $V=\sum_i\partial_{t_i}$, the number
$$
                    \sum_X\mu(X)\int_{\Delta}(d\alpha_X)^d      \tag{4}
$$
is independent of the form. Indeed for a second such form
$\beta$ the difference of integrands is the derivative of
$$
             \eta=(\alpha-\beta)\wedge
                   \sum_{j=0}^{d-1}(d\alpha)^j(d\beta)^{d-1-j}.
$$
The form $\eta$ descends to the quotient by time translation,
since it is invariant and its contraction with $V$ vanishes.
On the section, the face deleting visit $i$ has orientation
factor $(-1)^{i-1}$ in the remaining ordered coordinates,
including the first face $t_1=0$ and the last $t_{l-1}=1$.
The first face can also be written as a last face after
one twisted rotation, with the same sign since $l$ is odd.

For clarity, write $B_i$ for the sum over $X$ of $\mu(X)$
times the integral of $\eta$ on the tuple with entry $i$
deleted, in the **ordinary simplex orientation** of that
shortened tuple. Then (3) gives
$\sum_{i=1}^{l-1}(-1)^{i-1} B_i=0$.
For each $1\le i\le l-1$ rotate the original tuple once,
sending the deleted entry to position $i-1$. This rotates
the shortened tuple once as well. Its $l-1$ duration
coordinates are cyclically permuted, reversing orientation
since $l-1$ is even. Returning to the section does not
affect $\eta$. Thus $B_i=-B_{i-1}$, so each $B_i$ vanishes,
including $B_0$. Stokes now proves the independence in (4).

Use first the canonical form
$\alpha=\sum_i(t_{i+1}-t_i)\,dt_i$. On the section its
curvature is $\sum_{i=1}^{l-2}dt_{i+1}\wedge dt_i$.
The path on $2d$ indices has one perfect matching, so
(4) equals $(-1)^d d!/(2d)!$ by total mass one.

If the $d$ functions had no common zero, normalize their
vector to unit length, calling the components $u_j$. Use
$$
                \beta=\sum_{j=1}^d
                   \frac{\operatorname{Im}(\bar u_j\,du_j)}{w_j}.
$$
This is compatible and invariant, with $\beta(V)=1$.
But $(d\beta)^d$ is pulled back from a sphere of dimension
$2d-1$, so vanishes. The contradiction proves the common
zero assertion.

## From frequencies to changes

For each $h_j$ take the integrals in (2). They are
compatible by writing the integrals from $t_0$ to $t_0+1$
as sums over the occupied intervals. Each integrand is
periodic of period one, and translating the intervals
gives frequency $\pi(2k-1)$. Thus (2) holds simultaneously.

The number $b$ of changes of one resulting sign function
per unit of time is odd. If $b<2a_j+1$, form
$$
                          \prod_{\nu=1}^b\sin\pi(t-c_\nu)
$$
at its change times $c_\nu$ taken modulo one. This real
function agrees in sign almost everywhere with $h_j(t)$
up to one global sign, but uses only the positive and
negative odd frequencies of orders at most $2a_j-1$,
in units of $\pi$. This contradicts (2) by integration
against $h_j$, proving (1).

A useful companion is available at the same cost. For a
signing invariant under complementation take instead the
frequencies $2\pi k$, $1\le k\le a_j$. Its time function
is either constant almost everywhere or changes sign at
least $2a_j+2$ times per period. In the nonconstant case
subtract its mean, preserving both signs. If the number
of changes were a positive even integer at most $2a_j$,
the same sine product, now allowing the constant mode,
would contradict the vanishing integrals. These tests
can be mixed with the antipodal tests whenever the total
number of complex frequencies is at most $m-1$.

For the invariant tests the constant alternative includes
collapse to a single visit. It gives no conclusion on the
other visits without a further argument.

## A class with many alternating visits

Partition the complementary pairs into $c$ classes. In
class $j$ fix an arbitrary antipodal signing of the sets
belonging to its pairs. Over all tree paths let $b_j$ be
the largest odd number of visits that can be selected
in that class with alternating signs. Read the signs in
their original order, allowing arbitrary gaps. Write $b_j=-1$
for an empty class. Then
$$
                       \sum_{j=1}^c\frac{b_j+1}2\ge m .         \tag{5}
$$
In particular with two classes one can force at least
$2\lceil m/2\rceil-1$ such visits in a single class.
For a point sign on a class, alternation also requires
the corresponding point degree to be at least that large.

Indeed extend each class signing by **zero** off its class.
If (5) fails use $a_j=(b_j+1)/2$ in (2) with these masked
functions. Some class occupies positive time. Ignore its
zero intervals and read the surviving signs in antiperiodic
order. The sine-product proof still applies, placing one
root between successive nonzero intervals of opposite sign
and no root between consecutive intervals of equal sign.
It gives at least $2a_j+1$ changes including the twisted
closure. Taking one visit per run gives that many
alternating visits in the class, contrary to $b_j$.

The [positive projection at one point](Tree-Star-Visits.md#the-law-on-actual-sets)
concerns signed sums for prescribed visits. The existence
argument for (5) need not give such a sum. A class of
witnesses can have signed weight zero.
