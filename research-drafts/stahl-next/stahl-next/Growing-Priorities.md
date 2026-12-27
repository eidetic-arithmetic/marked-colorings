# Growing faces with a random priority on the readings

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Five witnesses on clean faces](Growing-Faces.md#a-lemma-on-words-and-marked-coordinates) ·
[The obstruction at diameter four](Four-Extra-Distance.md#where-the-argument-changes) ·
[Uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)

## An arbitrary number of extra labels

On the $n$-cube let the axes have integral weights $w_i\ge0$.
Take $N=\sum_i w_i+\Delta$ binary labels with opposite
readings at antipodes, $\Delta\ge1$. Write $r$ for the first
distance where the label distance exceeds the weight of the
moving axes by at least $\Delta$. Put
$$
             d=\Delta-1,\qquad
             H=1+\log\sum_{j=0}^d\binom Nj .
$$
With no bound on the changes across an edge,
$$
                    r\ll \sqrt{n\Delta H} .                    \tag{1}
$$
If every edge changes at most its weight plus one, then
$$
                    r\ll \sqrt{n H}+\Delta H .                 \tag{2}
$$
Both conclusions apply to $J(2n,n)$ with nonnegative
integral point weights, taking the sum of the two point
weights as the weight of an exchange. Use a matching cube
and give each axis the weight of its pair. In particular
for **every fixed $\Delta$** we have
$r\ll_\Delta\sqrt{n\log(2N)}$, even without an edge bound.
For word lengths bounded by a polynomial this is within
a logarithmic factor of the [three-label](Growing-Faces.md#the-bound)
and [four-label](Three-Diameter-Faces.md#four-extra-labels)
estimates. Those estimates remove the dependence on $N$.

We use a single random ordering of all words on every
face and both ends of every edge. The probability that a
new word takes precedence can be charged to the increase
in the logarithm of the number of choices. A difficulty
is that old choices disappear. The cost of their disappearance
is controlled by the **additional** marks of each choice
relative to the base corner, even when that corner itself
is heavily marked.

## A comparison with separate scales

At every corner $x$ let $W(x)$ be a binary word of fixed
length, $B(x)$ a set of at most $L$ marked axes.
Suppose that

* each class of $W$ has diameter at most $n-a$,
* two vertices at distance less than $b$ differing only
  on axes unmarked at **both** ends have words at distance
  at most $d$, and each has at most $d$ marks absent from
  the other,
* on such an unmarked edge the two mark sets have symmetric
  difference at most $c$.

Here $1\le a,b\le n$ and $c,d\ge0$. We can take $H$
to be **any** upper bound on one plus the natural logarithm
of the number of distinct clean words on each face used below.
Take $1\le R<b$, $R\le n/2$. Then
$$
              a\ll nH/R+L+dH+(1+c)R .                          \tag{3}
$$
In particular the separate scales $a,b$ can be different.
There is no connectivity condition on the clean readings.

For an axis set $I$ of size $t\le R$ and base $x$, use the
face at $x$ free on $P=I\setminus B(x)$. Let $A(x,I)$
consist of all distinct words of corners $z$ on this face
with $B(z)\cap P=\varnothing$. These include $W(x)$.
Every pair has word distance at most $d$. Thus for words
of length $N$ the displayed choice of $H$ works, with the
binomial sum ending at $N$ if $d>N$.

Fix a uniformly random priority ordering of all words and
let $D_I(x)$ be the first member of $A(x,I)$. Every class
of $D_I$ has diameter at most $n-a+2t$, for **each** ordering,
since the chosen word occurs within $t$ steps. Take $t$
uniform from $0,\ldots,R-1$, $I$ uniform of size $t$, and
$j$ uniform outside $I$, independently of the ordering.
Take $X$ uniform independently of these choices and put
$Y=X^j$, $I'=I\cup\{j\}$. The [mean degree bound](Growing-Faces.md#mean-degree-and-diameter)
gives
$$
                   \Pr(D_I(X)\ne D_I(Y))\ge (a-3R)/n            \tag{4}
$$
by allowing all $t$ inside directions, with the bound
trivial when $a<3R$.

## The cost of disappearing words

Fix $X,I$ and write $A=A(X,I)$, $A'=A(X,I')$. For every
word of $A$ keep one witnessing corner. These choices do
not use $j$ or the priority ordering. If $j\in B(X)$
nothing changes. Otherwise a witness can only be lost if
it marks $j$. Its marks outside $B(X)$ number at most $d$,
since it and $X$ differ on unmarked axes. Consequently
$$
     \mathbb E_j \delta\le d/(n-t),\qquad
     \delta=|A\setminus A'|/|A| .                              \tag{5}
$$
For fixed $A,A'$ the probability of a different first word
is $|A\triangle A'|/|A\cup A'|$, by exposing the first
word of their union. Put $u=|A'|/|A|$. This probability
is at most
$$
             2\delta+(\log u)_+\le \log u+ (2+2H)\delta .
                                                                    \tag{6}
$$
For the first inequality use
$|A\triangle A'|/|A|=u-1+2\delta$ and divide by at least
$\max(1,u)$, using $1-1/u\le\log u$ when $u\ge1$.
For the second, $u\ge1-\delta$, so for $\delta\le1/2$
the negative part of $\log u$ is at most $2\delta$.
Otherwise use the bound $H$ for that negative part.

Averaging $\log u$ over the sizes telescopes, since $I'$
is uniform of size $t+1$. Thus the chance the choice at
$X$ changes on adding $j$ is at most $H/R+O(dH/n)$.
Exactly the same bound holds at $Y$.

Unless $j$ is marked at an endpoint or $I$ meets
$B(X)\triangle B(Y)$, the two enlarged faces coincide
and give the same set of clean words. Their first words
are then identical. The first exception costs at most
$2L/(n-R)$ by uniformity of both endpoints. Conditional
on $X,j,t$ with $j$ unmarked at both ends, the second
costs at most $ct/(n-1)$, since $I$ is uniform outside
$j$. Together with (4) these estimates give (3).

## Applying the comparison

We can take $r\ge2$ and $d\ge1$, since for $\Delta=1$
some edge must spend more than its weight on a path to
a complement. Write $E$ for the excess. Complementing one
endpoint replaces $E$ by $\Delta-E$. Paths split into
lengths below $r$ give $|E|=O(\Delta n/r)$ everywhere.
Use the [uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
with these weights, orient the labels, and set aside any
surplus above $w_i$ at each axis. Mark every short axis
and every owner of a wrong retained prediction. There
are $L=O(\Delta n/r)$ marks. Take for the word all retained
error bits and the actual readings of the labels set aside.

Equal words give nonpositive excess, hence $a=r$ works.
On pairs differing only at unmarked axes, the word distance
is the excess and bounds the symmetric difference of the
marks. Thus $b=r$ and $c=d$ work, or $c=1$ with the
edge hypothesis. The choices are exactly those allowed
in (3). Also $H\ge\Delta\log 2$ since $N\ge\Delta$.

Take $R=\lfloor\eta r/(1+c)\rfloor$ for a sufficiently
small absolute $\eta>0$. If this is zero both claims
already follow from $r=O(\Delta)$. Otherwise absorb the
last term in (3) to get
$$
                 r\ll nH(1+c)/r +dH .
$$
This gives (2) and, when $c=d$, gives (1) since for
$\Delta H\ge n$ we may use $r\le n$.

## What this leaves open

At fixed diameter, an arbitrarily long path of clean
words may have many first-word changes under growth.
The argument charges them to $\log|A|$ and still works
when this path is part of a larger graph. The factor
depending on the number of names remains for unrestricted
diameter. To remove it one needs a stronger way of choosing
a reading or extra structure on which word families can
arise on many overlapping faces.
