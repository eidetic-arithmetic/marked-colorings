# The first four-unit interval with both middle ranks below the first threshold

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Opposite slices](Opposite-Slices.md#two-opposite-middle-choices) ·
[Balancing a cube](Exterior-Balancing.md#result)

## Result

Use the [actual marked setting](Opposite-Slices.md#two-distances)
with any complementary monotone extension. Let $r,q$ be
the first distances with excess at least three and four.
Then
$$
                  q\le2r-2\quad\Longrightarrow\quad
                  n-q>\tfrac87(r-64352) .                      \tag{1}
$$
In particular the conclusion in this range needs no
information on the first five-unit distance.

Put $m=n-q$. Suppose $q\le2r-2$ and
$m\le\tfrac87(r-64352)$. By the
[opposite-slice inequality](Opposite-Slices.md#two-distances)
we have $m>r$. Thus $m\le2r-2$. Splitting into two
distances at most $r-1$ gives an upper bound of four
for excess at distance $m$. In particular **odd excess
there is at most three**.

Take a shortest four-unit interval. The
[endpoint calculation](Opposite-Slices.md#endpoint-lists-at-four-units)
applies through the centering step, since the only use of
$m\le r$ was the bound on $1+2u_i+2v_j$, an odd excess
at distance $m$. Orient the endpoints low as in that
calculation.

Take every internal choice $C$ in the middle band
$q-r+1\le|C\cap J|\le r-1$. The two individual segments
have excess two, giving
[the two inclusions](Opposite-Slices.md#two-opposite-middle-choices).
Let $a$ count the names changed from the first endpoint
to both opposite choices, called $b$ there. Again
$2a-1$ is an odd excess at distance $m$, so $a\le2$.
The [offset calculation](Opposite-Slices.md#equal-losses-and-gains)
still gives $a=2$, with exactly one common and one unused
name on each of the two sides. We no longer conclude
$m=r$. Instead the same
[recovery of the lists](Opposite-Slices.md#recovery-of-every-point-list)
gives disjoint lists of size $s$ per internal point, all
other readings fixed, throughout this band. That recovery
uses only the two inclusions, the common and unused names
just counted and both parts of each split having size at
least two.

Match within each pool $I,J$, leaving one cross pair when
$q$ is odd. Every transversal has rank $\lfloor q/2\rfloor$
or $\lceil q/2\rceil$ in the band. Apply the
[cube obstruction](Exterior-Balancing.md#result) with $t=q$
for its internal dimension, $c=1$ and $b=64351$.
Indeed $q>r>b$ and $1\le m-r+b+1\le\lfloor m/8\rfloor$ by
the assumed failure. This proves (1).
