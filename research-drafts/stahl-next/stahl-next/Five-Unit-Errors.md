# Three errors on the whole family of five-unit intervals

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full lists](All-Five-Lists.md#result) ·
[Common starts](Five-Unit-Stars.md#a-star-of-deficient-pairs)

## Result

Suppose the first distance $t$ reaching excess five is
$n-2$ in a minimizing extension. On **any** shortest
five-unit interval, oriented from its
[endpoint of offset one](First-Five-Units.md#a-zero-on-the-exterior),
there are at most three errors in
the natural point lists and the constant names combined.
If any constant name is wrong there are at most two
errors in all.

More precisely use the [family with fixed $Z$](Five-Unit-Stars.md#a-star-of-deficient-pairs).
This gives the same description simultaneously on the entire slice
$$
        a+x,\qquad x\in\binom{I\cup D}{t+1}.
$$
The natural prediction there is
$$
   U_*+\sum_{i\in x\cap I} A_i+\sum_{j\in x\cap D}B_j+H(x).    \tag{1}
$$
Here $H(x)$ is the actual reading on five names $L,R,P,Q,W$.
The first three are the part of $C$ outside all $A_i$,
the last two are outside $C,U_*,V$ and all $B_j$.
The distance to (1) is at most three. At distance three

* every name of $U_*$ is present and every name of $V$ absent,
* **all included $B_j$ are complete**, and
* the three errors occur at three different points.

We give the finer description below. In particular one only
needs two kinds of reading at three errors and ordinary
offset, up to interchange of $Q,W$.


## Reading one interval

Take $X=Iab$, $Z=Icd$ with excess $-2$ at offset one,
$J=(Iabcd)^c$ and $Y=Z^c=Jab$. This part only uses
[the full lists](All-Five-Lists.md#result). Write
$$
 \begin{aligned}
 P(X)&=U+\sum_{i\in I} A_i+L+R+P,\\
 P(Y)&=U+\sum_{j\in J} B_j+Q+W .
 \end{aligned}
$$
The remaining names $V$ are absent at both ends.
First steps towards the other end at $X$ or $Y$ exchange
the two relevant point lists and respectively lose $L$
or gain $R$.

For a proper interior vertex $T$ of the interval write
$e=E(X,T), f=E(Y,T)$ and $h=|H(T)\triangle\{L,R,P\}|$.
Use $H(T)$ for its reading on the five displayed names.
Count errors as follows.

* Of the point lists already moved from $X$, let $u$ count
  all names still at their old value. Thus $u$ counts
  surpluses on missing $I$ points and omissions on present
  $J$ points.
* Of the lists still to move, let $v$ count all names at
  their new value. These are omissions on present $I$ points
  and surpluses on missing $J$ points.
* Let $w$ count all errors on $U,V$.

Then
$$
             e=h-u+v+w,\qquad f=5-h+u-v+w .                  \tag{2}
$$
Since $e,f\le4$ and $e+f=5+2w$ we have $w\le1$,
$e,f\ge1$. At distance one from either end there are no
errors, so take both distances at least two.


## Three steps suffice

Choose a vertex $S$ at distance $d$ along any shortest
path from $X$ to $T$. Put $g=E(X,S)$, and let $b$ count
those names changed from $X$ to $S$ that are unchanged
from $X$ to $T$. By cancellation
$$
                   e-g+2b=E(S,T)\le4 .                       \tag{3}
$$
Here $g\le d$ by the [step bound](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
Also $g\ge1$ for $d\ge1$, since the distance from $Z$
to $S$ is $2+d$, its excess is
[at least $-1$](Five-Unit-Columns.md#result) and $E(Z,X)=-2$.

At $d=2$ all four moved point lists and $L$ have
changed. Indeed take any of the preceding first steps.
Any change on it undone by $S$ would give
$E(S,S_1)\ge g-1+2>1$ for that predecessor $S_1$.
Varying the predecessor covers all four lists.

Consequently

* $e=4$ forces $u=0$ and $L$ absent, by (3) at $d=1$,
* $e=3$ forces $u\le1$, by (3) at $d=2$ using two
  selected errors if possible,
* $e=2$ permits at most two errors counted by $u$.

For the last point, any three such errors covered by two
departures and two arrivals already contradict (3).
Otherwise they lie at three distinct points on one side.
Choose $S$ at $d=3$ covering them. If $g\ge2$, comparison
with each one-step predecessor on this interval gives
$g-1+2\le2$ if a first change has been undone. Hence
all three errors contribute to $b$, impossible in (3).

If $g=1$, compare with each two-step predecessor.
Undoing two of its changes would give excess at least
$1-2+4>1$ on the last step. Since any two of the three
names changed at some such predecessor, $b\ge2$, again
impossible in (3).

Interchange $e,u$ and $f,v$ in these rules at $Y$,
using presence of $R$ in place of absence of $L$.
Indeed the same proof uses $X^c$ in place of $Z$.
In particular if $e=1$ then $f=4$, $w=v=0$ and $R$
is present. Thus $h\le4$ and $u=h-1\le3$. This completes
the proof of the bounds. For $w=1$ the excesses are
three and four, in some order.

## Equality and the common family

At three errors, the complete set of necessary alternatives
is as follows. Letters in the last column give the reading,
allowing $Q,W$ to be interchanged.

| $e$ | $f$ | $u$ | $v$ | $H$ |
|---:|---:|---:|---:|:---|
|1|4|3|0|$RQW$|
|2|3|2|1|$RQ,\ RPQW$|
|3|2|1|2|$R,\ RPQ$|
|4|1|0|3|$RP$|

Indeed for $e=2,u=2$ the two errors must lie on separate
points in the same pool, by (3) at $d=1$. That same
comparison forbids $L$, and the reversed test with $f=3,v=1$
requires $R$. Now use (2). The other middle row follows by
reversal. At $e=1,u=3$ the three points must all be different
in the same pool, by (3) at $d=2$. Again use reversal for
the last row.


For (1), choose **any** $p\in x\cap D$, which is possible
since $|I|=t$. The vertex lies on the interval from $Iap$
to $Y$, with $J=D-p$ and $U=U_*+B_p$. These intervals
give the identical prediction, with the identical error set.
At three errors $w=0$ in every such choice, giving the
assertion on all included $B_p$.

Finally the offset of (1) before errors is $|H|-2$.
All $u$ errors now increase it. The $v$ errors at
equality are all of one sign. To get offset zero or one,
the table leaves only

* $RQ$ with two surpluses at missing $I$ points and
  one omission at a present $I$ point, offset one,
* $RPQ$ with one surplus at a missing $I$ point and
  two omissions at present $I$ points, offset zero.

Both descriptions allow $W$ in place of $Q$.
