# A negative excess almost twice as far as the first three units

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The first five units](First-Five-Units.md#result) ·
[Exterior characters](Exterior-Characters.md#a-finite-threshold-inequality) ·
[Balancing with an error](One-Error-Levels.md#a-binary-distance-corollary)

## The theorem

Suppose there is a saving on $KG(2n,n-1)$ at demand $1+e(C)$,
with nonnegative integral marks. Take **any**
[complementary monotone extension](Opposite-Slices.md#two-distances)
after equalization. Write $r,q,t$ for the first distances
reaching excess three, four, five, respectively, and
$M=n-q$, $m=n-t$. Then
$$
                        \boxed{M\ge2r-O(r^{4/5}).}              \tag{1}
$$
The implied constant is absolute. Indeed for every power
of two $D\ge64$,
$$
 M\ \ge\ \max\left\{r,\ \min\left\{2r-33333,\
              \frac{r-5-150D^2-3D/2}{1/2+1/\sqrt D}\right\}\right\}.
                                                                    \tag{2}
$$
The point is that $M$ is the **largest distance with
negative excess**, by complementation. The first such
defect is already [within distance two](Two-Unit-Deficit.md#the-theorem).

The [six-point support theorem](Six-Point-Support.md#result)
gives $M\ge r$. If $m\ge r$ or $q\le2r-2$, the
[exterior estimate](Exterior-Characters.md#a-finite-threshold-inequality)
gives the fraction in (2). In the remaining case we prove
$M\ge2r-33333$ directly. Choosing $r^{2/5}\le D<2r^{2/5}$
for large $r$ then proves (1).

## The remaining case

Suppose $m<r$, $q\ge2r-1$, and $M\le2r-2$. By the
[boundary gap](Five-Boundary-Rows.md#the-gap),
$$
       t-q\ge r,\qquad t\ge3r-1,\qquad m\le r-2,
             \qquad t-q\le2r-2-m<q .
$$
Here $m\ge1$ as the excess at distance $n$ is three.
If $t<100000$, then $r\le33333$ and $M\ge r$ suffices.
Otherwise put $p=\lfloor t/2\rfloor$. We have
$m+1<r$, $3m\le2p$, $t-p<q$ and $t\ge2m+5$.

On any shortest five-unit interval with high starts
$X=IK,Z=IV$ and opposite end $Y=JK=Z^c$, there is a
[short loss row](Five-Central-Split.md#result).
In particular $m\ge2$, and all gain columns are full by
the [endpoint calculation](First-Five-Units.md#a-zero-on-the-exterior).
The [row coloring](Five-Row-Colors.md#the-bound)
gives at most nine short rows. Freezing these rows and
using [the general bound](One-Error-Levels.md#a-bounded-number-of-short-lists-at-five-units)
would already give an absolute constant. We reduce the
alphabet before balancing.

## Counting the names still free

Write $a$ for the number of short rows, $1\le a\le9$.
The $2t$ common lists have $2st-a$ distinct names among
the $2st+5$ distinguishing the endpoints. At each high
start there is one name common to the extra losses of
**all** rows, since there is a full row and the extra
sets meet pairwise. Write $L,R$ for these two names at
$X,Z$ respectively. The short rows have a second extra
name $\lambda_i$ at $X$, $\mu_i$ at $Z$. All extras are
outside the common lists and the two collections are
disjoint. Each secondary name occurs at most three times
by the row coloring.

Assign distinct secondary names to at least $a-2$ of
the short rows, choosing from $\lambda_i,\mu_i$.
Indeed any $u$ rows have at least $2\lceil u/3\rceil\ge u-2$
neighbors for $0\le u\le8$. At nine use the
[three-name bound](Three-Repeated-Names.md#result).
On each side at most two secondary names repeat, so there
are at least $9-4=5$ distinct names there. Adding two
universal dummy names now gives Hall's condition.

Pair each short row in $I$ with a different full row.
On each such pair fix one retained point, requiring the
short row to depart if assigned $\lambda_i$, to stay if
assigned $\mu_i$. Complete the pairing within $I,J$, with
one cross pair if $t$ is odd. Let the other $t-a$ pairs
vary freely. The arrival ranks are $p,t-p$.

Predict every common list by its point membership.
Also predict $L$ absent, $R$ present, each selected
$\lambda_i$ absent and each selected $\mu_i$ present.
These fixed predictions are all required by the
[first changes from the two ends](Three-Repeated-Names.md#the-partial-prediction).
Thus at most one of **all** these predictions fails.
The labels constant between the ends are fixed exactly.
Among the distinguishing names at most
$$
                   2st+5-(2st-a)-2-(a-2)=5
$$
are left. The alphabet therefore has size at most 32.
The [one-error bound](One-Error-Levels.md#a-binary-distance-corollary)
with $b(32)=17920$ gives
$$
                 r\le m+a+17920\le m+17929.
$$
As $M=m+t-q\ge m+r$, this finishes (2).
