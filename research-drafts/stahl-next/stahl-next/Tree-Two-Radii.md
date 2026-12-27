# Two point radii in reverse order

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The projection to geodesics](Tree-Blaschke.md#a-moment-theorem-on-actual-geodesics) ·
[The signed degree](Tree-Moment-Degree.md#the-degree) ·
[Radius order](Tree-Radius-Orders.md#the-answer-on-four-pairs)

## The second type of limit

In the [Blaschke projection](Tree-Blaschke.md#forcing-one-jump-at-every-point)
the order of the positive weights agrees with the order of the
radii. Reverse the radii at two consecutive points $p,q$ in
weight order. The new limits have an exact description. The
two points can move repeatedly, but the pattern is very rigid.

Take $n=2m$, $k=m-1$, $l=2k+1$. As usual $f_i$ is the
[finite Blaschke product](Tree-Blaschke.md#odd-blaschke-products-for-step-signs)
of the membership sign of point $i$ on a timed spanning tree
path. Use the positive coefficients of
$$
                       F(w)=\sum_i b_i f_i(a_i w).
$$
Require $b_i>\sum_{j>i} b_j$ in weight order. Take
$1>a_q>a_p>0$ and write $A=a_q$, $a=a_p$, $b=b_p$, $B=b_q$.
Require $b a^s>B A^s$ for $1\le s\le\lfloor k/2\rfloor$.
All earlier radii are above $A$ in decreasing order. The
later radii are distinct in decreasing order and sufficiently
small, then the later weights sufficiently small. An explicit
choice of range for the radii is given below.

At a zero of the $k$ positive coefficients of orders $1$ to $k$,
either every point changes exactly once, or the following
statements hold.

* Every point except $p,q$ changes exactly once. The two
  exceptional points each change $2s+1$ times in a half-period,
  for some $1\le s\le\lfloor k/2\rfloor$.
* There is a regular grid of $2s$ ticks in time modulo one.
  Read the changes of just $p,q$. In each open interval between
  consecutive ticks the list is $p,q$ or $q,p$, alternating
  from interval to interval, with one exception. In a single
  interval the indicated pair is repeated twice there, or
  instead one simultaneous change of $p,q$ occurs at a tick.
  Thus the ordinary four-step blocks are nested excursions
  $q,p,p,q$. The two additional changes have prescribed order
  on either side of a tick.

Replace the zero equations by the perturbed equations
$$
 [w^j]F(w)+\varepsilon\left(T_j+
                  v_j(i f_1(0))^{2j+1}\right)=0,
                       \qquad 1\le j\le k ,                       \tag{1}
$$
with the compatible tests of the
[moment theorem](Tree-Blaschke.md#a-moment-theorem-on-actual-geodesics).
Here and below take point one outside $p,q$, by renumbering
independently of weight order.

For almost every $v\in\mathbb C^k$ **every** limit as
$\varepsilon\downarrow0$ has one of two forms.

1. A geodesic as before.
2. A path of $m+2s$ actual single exchanges with the indicated
   pattern. Its point graph is a forest. Apart from isolated
   matching edges it consists of two stars at $p,q$, or two
   stars joined by the edge $pq$ in the simultaneous case.

This is a classification of possible limits. It does not
assert that the second type has a nonzero total degree.

## Two circles and a monomial

Separate the two exceptional terms for now. Suppose
$$
                 b f(a w)+B g(A w)=\text{constant}               \tag{2}
$$
with $f,g$ finite Blaschke products of total degree at most $k$,
at least one nonconstant.
The common degree is some $s\ge1$. Indeed the functions are
related by an affine transformation and rescaling. The map
$f$ takes the circle $|w|=a/A$ to a circle inside the disk,
since $g$ maps the unit circle to the unit circle.

We recall why this implies $f$ is a disk automorphism applied
to $w^s$. Send the image circle to a concentric circle by a
disk automorphism. For instance rotate its diameter on the
line through zero and its center to the real axis, then
send the hyperbolic midpoint of its two real endpoints to zero.
The new rational function $h$ has modulus one at radius one
and constant modulus $\rho$ at radius $a/A$. Reflection in
the two circles gives the rational identity
$$
                       h((a/A)^2 w)=\rho^2 h(w).
$$
Indeed the two reflection formulas express
$h(1/\bar w)$ and $h((a/A)^2/\bar w)$ as $1/\overline{h(w)}$
and $\rho^2/\overline{h(w)}$. The power series at zero now
has a single nonzero monomial. Thus $f$ is as claimed, and
(2) gives the analogous form for $g$.

A nonconstant monomial with zero constant coefficient in
either place would force both to be monomials, and
$b a^s=B A^s$. Excluding that case, put the moduli of the
two constant coefficients equal to $r_p,r_q$, respectively.
Comparing the common pole in $w^s$ and the opposite coefficients
at $w^s$ gives unit numbers $\xi,\eta$ with
$$
 \begin{aligned}
 f(w)&=\xi\,\frac{r_p+\eta w^s}{1+r_p\eta w^s},&
 g(w)&=-\xi\,\frac{r_q+\eta w^s}{1+r_q\eta w^s},\\
 r_p a^s&=r_q A^s=R_s,&
 b a^s(1-r_p^2)&=B A^s(1-r_q^2).
 \end{aligned}                                                    \tag{3}
$$
In particular
$$
             R_s^2=a^s A^s\,\frac{b a^s-B A^s}{b A^s-B a^s},
              \qquad 0<r_q<r_p<1.                              \tag{4}
$$
The inequalities follow from $a<A$ and $b a^s>B A^s$.
Conversely (3) gives (2).

### Separating all the other points

At an unperturbed zero, $F$ is constant by the total rational
degree bound $k$. All points before $p$ give constants by
the [dominant weight argument](Tree-Blaschke.md#forcing-one-jump-at-every-point).
Require the later radii to be smaller than
$$
                \min\big(\{a\}\cup
                      \{R_s^{1/s}:1\le s\le\lfloor k/2\rfloor\}\big).
$$
For all sufficiently small total later weight, the scaled
products at $p,q$ have no poles as close to infinity as a pole
of a later product. More precisely, the reciprocal moduli of
all their poles are strictly larger than every later radius.

To prove this, pass to a limit as the later weight tends to
zero. We may use compactness of the time simplices. The limit
at $p,q$ satisfies (2). Its scaled products are constants or
have pole reciprocal moduli $R_s^{1/s}$ by (3). Extra zeros
of unscaled Blaschke products escaping in the limit go to the
unit circle. Indeed one can pass to the limit factor by factor,
and every factor with a zero in the open disk remains a factor
there. A pole at infinity corresponds to a zero at zero, also
excluded here. Thus the additional scaled reciprocal moduli
tend to $a$ or $A$. This proves the assertion by compactness.

The rational sum of all later terms must now be constant,
since its poles, including any pole at infinity, cannot be
canceled by earlier terms. Apply the dominant weight argument
within the later terms. Hence each later product is constant
and the two exceptional products obey (2) exactly.

## The order of the short intervals

Write $\eta=-e^{-2\pi i s S}$ and take ticks
$S+j/(2s)$ modulo one. Let $T$ be the unique time modulo one
with $\xi e^{\pi iT}$ imaginary. The jumps of either exceptional
point are exactly where
$$
        e^{\pi i t}\xi
         \frac{r+\eta e^{2\pi i s t}}{1+r\eta e^{2\pi i s t}}     \tag{5}
$$
is imaginary, for $r=r_p,r_q$ respectively. Indeed (3) of the
[step sign calculation](Tree-Blaschke.md#odd-blaschke-products-for-step-signs)
has real part of the indicated sign between jumps and takes
values $\pm i$ at jumps. The extra minus sign for $q$ does not
affect the test.

The argument of (5) is strictly increasing with $t$.
Between consecutive ticks its increase is
$\pi+\pi/(2s)$ since the fractional factor traverses one
semicircle. At each endpoint the fractional factor is $1$
or $-1$, independent of $r$. Thus the interval contains
one jump for each point, with an additional jump of each
precisely if $T$ is in its interior. If $T$ is a tick
itself there is a common jump there instead.

On each open interval the derivative of the argument with
respect to $r$ has sign
$$
                  -\operatorname{sgn}\operatorname{Im}
                           (\eta e^{2\pi i s t}).
$$
Indeed the derivative is $-2\operatorname{Im}(\eta e^{2\pi i s t})/
|r+\eta e^{2\pi i s t}|^2$. At a fixed interior point the
arguments for the two parameters differ by strictly less
than $\pi$ since the fractional factors are on the same
open semicircle. So on $(S,S+1/(2s))$ the larger parameter
$r_p$ crosses first, with interlacing if both points cross
twice. On the preceding interval $q$ crosses first. This
proves the asserted list, including the two possibilities
at the extra pair.

When $A$ decreases to $a$ with fixed $b>B$, both $r$'s
tend to one. Away from the ticks $S+j/s$ the fractional
factor tends to one. In particular for $T$ away from the
ticks the list near each $S+j/s$ is exactly $q,p,p,q$ for
all sufficiently close radii. The two jumps near $T$ are
$p,q$ if $T$ is in the first half of the corresponding grid
interval of length $1/s$, and $q,p$ in the second half.

## Perturbing the zero equations

The [common zero theorem](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)
applies to (1). Consider any sequence of solutions tending
to a limit, passing to a subsequence with a fixed ordered
tree. By continuity the limit satisfies the unperturbed
classification. If all products at the limit are constants,
the [first order and dimension argument](Tree-Blaschke.md#the-first-order-terms-at-the-boundary)
applies without change. It uses just distinct radii from
that point on.

Suppose (3) holds at the limit with degree $s\ge1$. The
claim will follow by separating off $2s$ complex directions
for the surviving products. This separation also records
which equations still constrain the visits.

Factor every product before the limit as $g_i C_i$, where
$g_i$ contains the factors whose zeros stay in the open
disk and $C_i$ those whose zeros approach the boundary,
normalized to have positive constant coefficient. Thus
$g_i\to f_i^0$, the limiting product, with $\deg g_p=\deg g_q=s$
and all other $g_i$ constant. Write
$$
 D=\sum_{i,\alpha}(1-|\alpha|^2)
$$
over the zeros of the $C_i$, counting multiplicities.
There are at most $k-2s$ such zeros. Each tends, along the
subsequence, to $e^{2\pi i t}$ for a time $t$ at which the
original point exchanges were grouped. This follows from
the exponential formula as in the
[single-jump calculation](Tree-Blaschke.md#the-first-order-terms-at-the-boundary).
No factor can disappear through an arc free of the original
jumps, since the limiting transform has modulus one there.

For a function $H$ analytic at zero write $[H]$ for the
vector of its coefficients of orders $1,\ldots,k$. Let
$P(w)$ be the product of the denominators of $g_p(a w)$ and
$g_q(Aw)$ with constant term one. Project coefficient vectors
modulo the $2s$-dimensional complex space
$$
           W_P=\{[L(w)/P(w)]:L(0)=0,\ \deg L\le 2s\}.
$$
The dimension follows by triangularity of the series at
zero. The space depends continuously on $P$, and in the
limit its denominator is
$P_0(w)=(1+R_s\eta w^s)^2$. In particular the positive
coefficient vector of $\sum_i b_i g_i(a_i w)$ is in $W_P$.

The remaining first variations, modulo $W_P$, are
$$
 [F]=-\sum_{i,\alpha} (1-|\alpha|^2)\,
           b_i f_i^0(e^{2\pi i t})\,
            \big((a_i e^{-2\pi i t})^j\big)_{j=1}^k+o(D),          \tag{6}
$$
where $t$ is the limiting time of each $\alpha$. To verify
this, the normalized factor for $\alpha$ in $C_i(a_i w)$
equals
$$
          1-(1-|\alpha|^2)
             \left(\frac12+\frac{u w}{1-u w}\right)
                     +o(1-|\alpha|^2),\qquad u=a_i e^{-2\pi i t},
$$
through order $k$. This is the usual expansion of an
individual Blaschke factor at zero. In the term involving
$u w/(1-u w)$, replace $g_i(a_i w)$ by its value at $w=1/u$.
The difference divided by $1-u w$ has the original denominator
of $g_i(a_i w)$ and a numerator of degree at most one less.
Thus after multiplying by $u w$ its vector is in $W_P$.
The term with $1/2$ is in that space as well, after an
irrelevant constant is subtracted. This proves (6).

The grouped columns on the right of (6) are independent
modulo $W_{P_0}$. Indeed the different nodes $u$ are nonzero
and are not reciprocals of zeros of $P_0$, by the radius choices.
The rational functions $u w/(1-u w)$ together with $L/P_0$
have a common denominator of degree at most $k$ and numerator
degree at most $k$. If their sum has zero coefficients of
orders $1,\ldots,k$ it vanishes identically, since it also
vanishes at zero. The simple poles for the distinct $u$
then give independence.

It follows that $D=O(\varepsilon)$. Otherwise divide (1)
modulo $W_P$ by $D$ and take limits of all normalized
weights in (6). The nonnegative weights sum to one, and at
each node they carry a common nonzero multiplier, contradicting
independence. As before, an empty sum causes no difficulty.
Normalize time by point one entering at zero. Dividing by
$\varepsilon$ instead gives the necessary equation
$$
  (T_j+v_j)_{j=1}^k
       \equiv\sum_{i,t}\lambda_{i,t} f_i^0(e^{2\pi i t})
            \big((a_i e^{-2\pi i t})^j\big)_{j=1}^k
                          \pmod{W_{P_0}},                       \tag{7}
$$
with at most $k-2s$ positive real weights.

### The dimension count with two exceptional points

If there is no common jump at $p,q$, the $4s+2$ exceptional
times require at least $4s+2$ of the $2m-2$ other points.
Indeed each time group is a nonempty subforest, and its
odd-degree vertices are exactly the points that change.
At least two points change. There remain at most $m-2s-2$
additional times. The two unit parameters in (3) contribute
two more real parameters, one lost to time translation.
The total number of free times is at most
$$
                          m-2s-1=k-2s .
$$
If there is a common jump, it is unique. Now only $4s$
other points are required at the exceptional times, allowing
one further time, but $T$ must be a tick and this costs
one parameter. We obtain the same bound. In either case
equality requires exactly two points changing in every group.

For fixed discrete data the allowed $v$ in (7) are thus
a smooth image of at most $k-2s$ time parameters,
$k-2s$ real weights and $4s$ real coordinates in $W_{P_0}$.
Smoothness follows from the simple angle crossings in (5)
and the power series description of $W_{P_0}$. One can work
in local phase coordinates and fix translation by $S=0$
before shifting to put the jump of point one at zero.
Any deficit in these counts gives measure zero in
$\mathbb C^k$. There are only finitely many discrete data,
so for almost every perturbation every group changes exactly
two points.

Each group is therefore a simple path on the original
point tree, apart from isolated points. Contract its internal
turns to get a single edge between its endpoints. This
preserves the forest property since a cycle of the new
edges would give a closed trail of distinct edges in the
original tree. The degrees are $2s+1$ at $p,q$ and one
elsewhere, as claimed.

## Which colors are measured to first order

There is a direct color test at the crossing. We give it
for the two disjoint stars, with the remaining exchanges away
from the indicated special times. Keep the phases in (3)
fixed, with $T$ not a tick, and put
$\tau=\log(A/a)\downarrow0$. Write
$$
 D_p=\frac{s B}{b-B},\qquad D_q=\frac{s b}{b-B}.
$$
Then $1-r_i=D_i\tau+O(\tau^2)$ for $i=p,q$, by (3).

At $L=S+j/s$ choose $y_-<0<y_+$ so that
$$
       -\xi e^{\pi i L}\frac{1+i y}{1-i y}
                             \quad\text{is imaginary}.
$$
There are two such values with $y_-y_+=-1$. The two nearby
jumps at point $i$ occur at
$$
           L+\frac{D_i\tau}{2\pi s}\,y_\pm+O(\tau^2).
$$
Indeed put $t=L+(1-r_i)y/(2\pi s)$ in (5) and cancel the
common vanishing factor. This gives the displayed equation
at $r_i=1$ with simple roots. At the separate pair of jumps
near $T$ the times are
$$
                 T+\frac{D_i\tau}{\pi}
                       \cot(\pi s(T-S))+O(\tau^2).
$$
This follows by differentiating the argument in (5) at
$(t,r)=(T,1)$, where the two partial derivatives are
$\pi$ and $\cot(\pi s(T-S))$.

For a signing $h$, integrate its step value in a small fixed
neighborhood of $L$, and compare with the visit list where
the four exchanges are applied together at $L$. If the
two outer signs agree at $c$, use the loss
$1-c h$ as integrand. Write $h_1,h_2,h_3$ for the signs
at the three intermediate visits of the list $q,p,p,q$.
The coefficient of $\tau$ in the excess loss is
$$
 \frac{(-y_-)(D_q-D_p)(1-c h_1)
         +(y_+-y_-)D_p(1-c h_2)
         +y_+(D_q-D_p)(1-c h_3)}
      {2\pi s}.                                                  \tag{8}
$$
In particular the three interior visits have strictly positive
coefficients. At $T$ with equal outer signs $c$ the excess
loss instead has coefficient
$$
            \frac{s}{\pi}|\cot(\pi s(T-S))|(1-c h_*),            \tag{9}
$$
where $h_*$ is the color between the two single exchanges.
Both formulas follow by taking the indicated time differences.
For an integral against a continuous time function, multiply
the coefficient by its value at the collision. Hence these
readings can also enter compatible Fourier tests.

### A necessary contact at a first pair of collisions

Take $s=1$ and a path of disjoint exchanges to a complement
in which two disjoint groups of four points each are exchanged
simultaneously at two distinct times. Each such group has two
points leaving and two arriving. The rest are ordinary single
exchanges. Assume the two special times are not half a unit
apart and the grouped path has one change.

If there is no one-change geodesic, at one of the two special
times the outer signs are equal and **every** direct
intermediate sign is opposite. Indeed a group with opposite
outer signs can be split by any of its four intermediate
choices, and a group with equal outer signs can be split
at no cost if just one choice agrees. The two choices can
be made independently since no points are reused.

Each of the two groups can play the role of $T$ with the other
at $S$. Each of its four intermediate choices is measured
by (9) when its outer signs agree. To realize it, assign
$p,q$ to the first and second exchanges in the order given
by (5), or the reverse assignment if $q$ goes first. In
each of the two exchanges choose the endpoint giving the
required membership of its center before the jump. At $S$
split the four other points into two leaving-arriving pairs,
one per center. The first jump of a center uses whichever
leaf then differs from that center, the second the remaining
leaf. This gives the two star orders. All the other exchanges
remain unchanged.

These are actual faces of tree time simplices. In any ordered
forest path to a complement, take one edge in each component
except one, and expand each of those edges through a point of
the remaining component. Use the unique order dictated by
membership and put the two new exchanges at the same time.
This connects the components, giving a tree with the same
visible timed path.

Thus at a failure one whole choice of which group is $T$
has the **maximum** coefficient in (9) on every direct
resolution. This identifies the obstruction in terms of
the closing short intervals. Forcing a smaller loss somewhere
in both choices of $T$ remains open.
