# A full shortest four-unit interval always exists at equality

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Changing a short index](Four-Unit-Pivots.md) ·
[Central zeros on full intervals](Low-Exterior-Zero.md)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
take a minimizing extension and suppose $q+r=n$.
Then **some shortest four-unit interval has all
common lists full**. In fact from any such interval
with a shortage one can keep one endpoint fixed
and move the other by two exchanges at a time
until all lists are full.

Orient the endpoints $X=IK,Y=JK$ with offsets one,
by complementing both if necessary. If there is
a short list, choose the order of the endpoints so
that a departure $i\in I$ at $X$ has a short list.
Keep the notation and conclusions of
[four-unit pivots](Four-Unit-Pivots.md#result-and-notation).

Choose $j\in J$, $u\in K$ different from $u_0$,
and $v\in V$ with $H_v=G_v$. Then
$$
                   X_j=X-i+j,\qquad Z=X_j-u+v
$$
have offsets zero and one respectively. The interval
$Z,Y$ is shortest with excess four, with full
common lists on departures at $Y$ and at the
new point $v$.

## The old full lists survive

Consider $h\in I-i$ with full common list $A_h$ on
the original interval. The vertex $X_j$ contains
all of $A_h$, since the step removing $i$ avoids
$A_h$ by disjointness against the gains at $Y$.
The vertex
$$
                         X-h+j=X_j-h+i
$$
contains none of $A_h$ by the original interval.
Thus **all available losses at $X_j$ on removing
$h$ are exactly $A_h$**, since the loss capacity
there is $s$.

Let $L_h$ be the $s+1$ losses on the step from
$Z$ removing $h$ and adding $u$. Its gains are
$D_u$ by the new full common list on $u$. Since
$X_j\to Z$ lost $D_u$ and gained $G_v+\gamma$,
we obtain
$$
           P(X_j-h+v)=P(Z-h+u)
                      =\big(P(X_j)\cup(G_v+\gamma)\big)
                           \setminus L_h .
$$
Consequently $L_h\subseteq A_h\cup(G_v+\gamma)$.
But $L_h$ avoids the available gains $H_v=G_v$
at $Y$ by [off-row disjointness](Opposite-Slices.md#endpoint-lists-at-four-units)
on the new interval, since $v\ne h$. Hence
$$
                           L_h=A_h+\gamma .
$$
The gains on adding $h$ at $Y$ are still $A_h$.
This proves that every old full list at a surviving
departure of $X$ is still full at $Z$.

Since $i$ was short, the number of short lists
strictly decreases. If any remain they are
departures at $Z$, so the argument repeats with
$Y$ fixed. This proves the result.
