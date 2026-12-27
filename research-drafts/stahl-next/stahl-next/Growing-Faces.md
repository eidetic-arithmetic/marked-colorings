# First excess within square root distance

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[Uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[Centers on random faces](Face-Centers.md#why-the-center-occurs) ·
[The independent walk proof at the two-thirds power](Rare-Error-Walk.md#result)

## The bound

Let $s$ be a nonnegative integer. Take $2sn+3$ binary labels on
the $n$-cube, opposite at antipodes and changing in at most $2s+1$
positions across each edge. Let $r$ be the least distance at
which the label distance exceeds $2s$ times input distance by
at least three. Then
$$
                          \boxed{r\ll\sqrt n}.                   \tag{1}
$$
The constant is absolute. This also holds on $J(2n,n)$ with
input distance in exchanges, by restricting to any matching
cube. In particular (1) holds in [every actual marked
extension](Opposite-Slices.md#two-distances) uniformly in the
weights.

We will grow a face one axis at a time. A single corner carrying
a new reading counts, however unlikely it is to be sampled.
Five distinct readings identify a center. Even if that center
is absent, the distinction between absent and present can change
only a bounded number of times along a nested family of readings.
We count the steps at which readings can be lost separately.

## Mean degree and diameter

A set $A$ of cube diameter at most $d$ has mean internal degree
at most $d$. To prove this, compress a coordinate by moving
each singly occupied fiber to its lower point. This preserves
size and does not decrease the number of internal edges. Indeed
edges in the compressed direction are unchanged, and between
two neighboring fibers we attain the smaller of their sizes.
Diameter does not increase. A newly separated pair in the
compressed direction has one point in a doubly occupied fiber,
so the same distance was available before compression.

Repeat to get a downset, terminating since any nontrivial step
lowers the sum of sizes of the sets. For the downset, couple
a uniform member $Z$ with a uniform subset $U$ of $[n]$ so that
$Z\subseteq U$. Reveal coordinates in order. Given any prefix
of $Z$ of positive probability, its next bit has probability
at most $1/2$ of being one, by downward closure. Use the same
fresh uniform random number to choose this bit and the fair
bit of $U$. Using the reflected random numbers gives another
uniform member $Z'$ contained in the complement of $U$.
Consequently
$$
                      2\mathbb E|Z|=\mathbb E d_H(Z,Z')\le d .
$$
The left side is precisely mean internal degree in the downset,
by counting downward edges.

## A lemma on words and marked coordinates

At each corner $x$ of an $n$-cube put a binary word $W(x)$ and
a set $B(x)$ of at most $L$ marked axes. Fix $1<r\le n$. Suppose

1. Each class of equal words has diameter at most $n-r$.
2. If $x,y$ differ only on axes unmarked at **both** ends and
   their distance is less than $r$, their words have distance
   at most two.
3. On an edge unmarked at both ends the words differ by at most
   one bit and $|B(x)\triangle B(y)|\le1$.

Then
$$
                         r\ll \sqrt n+L .                        \tag{2}
$$
There is no restriction on the word length.

For an axis set $I$ of size $t<r$ and a corner $x$, take the face
through $x$ with free axes
$$
                           P=I\setminus B(x).
$$
Use **all** its clean corners, meaning those $z$ with
$P\cap B(z)=\varnothing$. This includes $x$. Write $A(x,I)$
for the set of their distinct words. By hypothesis 2 this set
has diameter at most two. A family of at least five such words
lies in a unique Hamming ball of radius one, by the
[star calculation](Face-Centers.md#why-the-center-occurs).

Define a rank $b(x,I)$ and choose a word $D_I(x)$ by the
following rules, with a fixed total order on words.

| Clean words | Rank | Chosen word |
| --- | --- | --- |
| At most four | $|A(x,I)|$ | Least member |
| At least five, center absent from $A(x,I)$ | 5 | $W(x)$ |
| At least five, center in $A(x,I)$ | 6 | Center |

Every chosen word occurs within distance $t$ of $x$. Hence for
fixed $I$ every class of $D_I$ has diameter at most $n-r+2t$.

Keep at most five clean witnesses for the rank at $x,I$,
chosen before the next axis is known. Keep one per word when
there are at most four words. Otherwise keep five distinct
words, including the center if present. Always include $x$
itself among the witnesses. Their combined mark set $M(x,I)$
has size at most $5L$ and includes $B(x)$.

## Adding an axis

Take $j\notin I$ with $t+1<r$ and write $I'=I\cup\{j\}$.
If $j\notin M(x,I)$, the old witnesses remain clean on the
enlarged face. Thus $b(x,I')\ge b(x,I)$. In particular, when
the old rank is six the five witnesses determine the center
uniquely and exhibit it.

Put $y=x^j$, obtained by flipping axis $j$. Suppose that

* $j$ avoids $M(x,I)$ and $M(y,I)$,
* $I$ avoids $B(x)\triangle B(y)$,
* neither rank increases on passing from $I$ to $I'$.

Then $D_I(x)=D_I(y)$. Indeed the old free axes are identical
and the two enlarged faces coincide. Their common rank equals
both old ranks. For ranks up to four all old words on each
side were witnessed and so survive. Hence the old word sets
are identical. For rank six both old centers are the common
center. For rank five both $W(x)$ and $W(y)$ are leaves of
the same star with its center absent. Distinct leaves are at
distance two, impossible on this unmarked edge by hypothesis 3.

## Counting the changes

Assume $r\ge20$ and put $R=\lfloor r/10\rfloor$. Choose $t$
uniformly from $0,\ldots,R-1$, then a uniform $t$-set $I$ and
a uniform $j$ outside it. Independently take $X$ uniform, and
write $Y=X^j$. At fixed $I$, apply the mean degree estimate
to each class of $D_I$. Averaged over $X$ at least $r-2t$
directions lead to a different class. At most $t$ of them
can belong to $I$. Thus
$$
            \Pr(D_I(X)\ne D_I(Y)\mid I)
                      \ge\frac{r-3t}{n-t}\ge\frac{7r}{10n}.     \tag{3}
$$

At $X$ the probability of hitting the witness marks is at most
$5L/(n-R)$. The rank change $b(X,I')-b(X,I)$ has expectation
at most $5/R$ by telescoping, since $I'$ at size $t+1$ is
uniform and ranks lie between one and six. Off a hit the
change is nonnegative. On a hit the decrease is at most five.
It follows that
$$
      \Pr(\text{hit at }X\text{ or strict rank increase at }X)
                  \le 5/R+30L/(n-R).
$$
This holds at $Y$ as well since $Y$ is uniform independently
of $(t,I,j)$.

Finally, conditional on $t,X,j$ the mask is uniform among
$t$-sets avoiding $j$. On an edge unmarked at both ends the
chance that the mask meets $B(X)\triangle B(Y)$ is at most
$t/(n-1)$ by hypothesis 3. All edges marked at an end were
already counted as hits. The preceding section and (3) give
$$
             \frac{7r}{10n}\le\frac{10}{R}
                  +\frac{60L}{n-R}+\frac{R}{n-1}.                \tag{4}
$$
As $R/(n-1)\le r/(5n)$, this gives $r\ll n/r+L$ and proves (2).

## Application to complementary labels

For completeness write $E(x,y)=d_H(f(x),f(y))-2s\,d_H(x,y)$.
For $r\ge2$, breaking a shortest path into segments of length
at most $r-1$ gives $E\le2\lceil n/(r-1)\rceil$ everywhere.
As $E(x,-y)=3-E(x,y)$, we have $|E|\ll n/r$ everywhere.
Apply [uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
with weights $2s$ and reverse individual labels as there.
Retain at most $2s$ assigned labels on each axis, moving the
excess to a separate list. There are $O(n/r)$ short axes
with fewer than $2s$ retained labels, and at **every** corner
only $O(n/r)$ retained labels disagree with their assigned bit.

Use the binary word $W(x)$ consisting of the errors, one bit per
retained label, followed by the actual readings of the separate
list. Mark the fixed short axes and the owners of the current
errors, so $L\ll n/r$.

* Equal words give $E\le0$, since every retained label then
  changes exactly when its axis moves. Complementing the second
  vertex gives excess at least three, so the original distance
  is at most $n-r$.
* When all moving axes are unmarked at both ends, their lists
  are full and correct at both ends. They pay the baseline
  exactly. The excess is precisely the word distance, since
  every change on a stationary list is an error difference.
  This gives hypothesis 2 and the word bound on edges.
* On an unmarked edge at most one error bit can therefore
  change. Taking the owners of the erroneous labels and adjoining
  the same fixed short axes at both ends changes the mark set
  by at most one element. This gives all of hypothesis 3.

Now (4) gives $r\ll n/r$ and proves (1).
