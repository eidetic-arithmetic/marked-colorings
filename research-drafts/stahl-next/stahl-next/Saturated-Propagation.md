# Propagating three lost units through the ordinary exchanges

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[Private errors](Private-Errors.md#the-interval-for-all-good-pairs) ·
[The saturated rectangle](Three-Lost-Units.md#the-saturated-rectangle) ·
[Deficits near one exchange](Four-Unit-Copies.md#many-witnesses-of-the-deficit)

## The theorem

In every equalized monotone complementary extension of an
actual marked saving on $KG(2n,n-1)$ let $t$ be the first
distance of excess at least five. Fix any $A>0$. If for
some distance $d$ the uniform ordered pair at that distance
satisfies
$$
                         \Pr(E(X,Y)\le-3)\ge n^{-A},
$$
then
$$
                        \boxed{t\ll_A\sqrt{n\log(2n)}} .         \tag{1}
$$
The bound is uniform over $d$ and over all weights. Thus in
any sequence with $t/\sqrt{n\log(2n)}\to\infty$, the
excess is in $[-2,5]$ at every distance outside a fraction
smaller than any fixed inverse polynomial, by complementation.
The [polynomial supply of two-unit deficits](Four-Unit-Copies.md#many-witnesses-of-the-deficit)
would have to come almost entirely from **exactly** two
lost units.

Assume for contradiction such a sequence violating (1).
Use the [private error sets](Private-Errors.md#the-interval-for-all-good-pairs)
with $D>A+12$. We use that at good vertices the sets
$U(X)$ have size at most two and are tails in **one
common order of rarity**, with the threshold allowed to
depend on the vertex. In particular if $U(X)\subseteq T(Y)$
and $U(Y)\subseteq T(X)$ these tails are nested. For good
vertices write
$$
          E^Y(X,Y)=E(X,Y)+
            2\sum_{a\in T(X)\cap U(Y)}(1-2[i(a)\in X\triangle Y]).
$$
Here $i(a)$ is the owner of $a$. The two bounds used below are
$$
                         -1\le E^Y(X,Y)\le4 .                  \tag{2}
$$

## The price after moving the shared owners

Suppose $X,Y$ and their radius-two neighborhoods are good,
$d(X,Y)\le n-t$, and $E(X,Y)\le-2$. Put
$$
         J=\{i(a):a\in T(X)\cap U(Y),\ i(a)\notin X\triangle Y\}.
$$
It is nonempty by (2). Move from $X$ to $Z$ by changing
these points with as few exchanges as possible. Use a spare
point on the opposite side of $X$ if needed, or two such
points for two owners on the same side. Use only spares
outside $X\triangle Y$. Write $h=d(X,Z)$, so
$d(Z,Y)=d(X,Y)+h$.

Let $R$ and $S$ count the members of $T(Z)\cap U(Y)$
whose owners are respectively stationary and moving
between $Z$ and $Y$. Each of the $R$ names was correct
at $X$, by the definition of $J$. Its owner is unchanged
throughout, so the name changed both from $X$ to $Z$
and from $X$ to $Y$. Thus
$$
 \begin{aligned}
        -1&\le E^Y(Z,Y)=E(Z,Y)+2R-2S\\
          &\le E(X,Y)+E(X,Z)-2S\le E(X,Y)+h-2S.                \tag{3}
 \end{aligned}
$$
This is the [overlap calculation](Three-Lost-Units.md#a-comparison-using-just-the-shared-errors)
applied directly to private errors. In particular $E(X,Y)\ge-3$.

## Saturation forces propagation

Suppose $E(X,Y)=-3$. Then (3) forces $h=2$, so both
private errors at $Y$ are shared, on distinct stationary
owners on the same side. Reversing the roles, both
private errors at $X$ are likewise shared. By nesting
$$
                           U(X)=U(Y)=\{a,b\}.
$$
Complementing the pair if needed we can assume the owners
$i,k$ are in $X\cap Y$. The names are absent at both
vertices. For every two spare points $j,l$ outside
$X\cup Y$ take $Z=X-i-k+j+l$. In (3) we have $R=0$ and
equality, so $S=0$, $E(X,Z)=2$ and $E(Z,Y)=-1$.
In particular $a,b$ remain absent at $Z$.

All first steps from $X$ towards $Z$ are full and
retain these absences. Indeed they use the entire
two-step budget so no change can be undone. By
[gain saturation](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
the step adding $j$ realizes all possible gains on
that arrival. Hence at
$$
             X'=X-p+j,\qquad p\in(X\cap Y)-\{i,k\},
                 \qquad j\notin X\cup Y,
$$
both $a,b$ are still absent. They are stationary errors
shared by $X$ and $X'$. Here the **upper** bound in (2)
with $U(X)$ gives
$$
              E(X',X)+4\le4 .
$$
Consequently $E(X',Y)\le E(X',X)+E(X,Y)\le-3$.
When the radius-two neighborhood of $X'$ is good and
$d(X',Y)\le n-t$, (3) gives equality and we can repeat
with the very same $U(Y)$. By complementation the rule
also works for two owners outside $X\cup Y$. Every
distance-increasing exchange avoiding the two owners
propagates the deficit.

## A path reaching the forbidden distances

Choose the initial ordered pair uniformly at distance $d$.
Necessarily $d\le n-t$ by $E(X,Y^c)=3-E(X,Y)$.
Continue from $X$ along a uniformly random shortest
path to $Y^c$, keeping $Y$ fixed. Every path vertex is
uniform on the middle layer by permutation symmetry.
The probability that any of their radius-two neighborhoods,
or that of $Y$, contains a vertex that is not good is
$O(n^{5-D})$ by a union bound.

Conditional on any starting pair with deficit at least
three and good neighborhoods, the chance that the path
avoids both owners through distance $n-t+1$ from $Y$ is
$$
                    \frac{(t-1)(t-2)}{(n-d)(n-d-1)} .
$$
Indeed it uses independent random orders of departures
and arrivals and the two owners are on the same side.
For large $n$ this probability is at least $n^{-2}$.
Thus with positive probability we have the initial
deficit, all required good neighborhoods and avoidance
through that distance. Propagation gives excess at most
$-3$ at distance $n-t+1$, where complementing forces
at least $-1$. This proves (1).
