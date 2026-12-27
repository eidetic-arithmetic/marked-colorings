# Moving a Hilton–Milner center

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $n\ge14$ points take a minimum-mass saving with exactly six
positive weights, supported on $B$. Suppose a maximal
Hilton–Milner class is centered at a unit $x$. Among the
other unit marks, **at most one** can center a maximal class
whose members missing the center all contain a common four-set.
If $y$ is such a mark the four-set must be $B\setminus\{x,y\}$.
The other weights are arbitrary.

Write $E_v=B-v$. The exception of the class at $x$ must be
$E_x$ by [repair](repair.md#one-exception). At a second unit
$y$ we have $P(E_y)=P(E_x)=L$, a palette of size $W$.
For every $z\in B$ we have $P(E_z)\subseteq L$.
Write $T=B\setminus\{x,y\}$. Let $F$ be the class at $y$,
with all exceptions through a four-set $Q$ off $y$.
By maximality it contains every site through $y$ meeting $Q$.

## A class outside the common palette

Suppose $F\notin L$. Then $Q$ misses $T$, since otherwise
$F$ would serve $E_x$. Erase the unit at $x$ and its
Hilton–Milner class. This leaves a single deficit at $E_x$,
which contains $y$ and is not in $F$. Moreover every site
with $x$ as its only point of $B$ has a spare name. It used
to require two and the erased class did not serve it.

Now [erase $F$ and the unit at $y$](repair.md#exceptions-through-a-common-trace).
Start with the tight exceptions, processing the other colors
at $Q+y$. There is one extra condition to check. We must
avoid dropping $E_x$, so erasure of the unit at $y$ pays its
existing deficit.

* If $x\notin Q$, the site $Q+y$ misses $E_y$. None of its
  names belongs to $L$, so none can drop $E_x$.
* If $x\in Q$, exceptions avoiding $E_x$ have $x$ as their
  only point of $B$. They were already slack, so no addition
  is disjoint from $E_x$.

The surviving exceptions are $Q+i$ with $i\in T$ and retain a
common name from $Q+y$, other than the erased color. Indeed only
these leaves have positive weight, and $Q+y$ still had at least
two names before this erasure. If just one survives, use the
[last repair](repair.md#exceptions-through-a-common-trace)
with an ordinary point of $Q$. This addition meets $E_x$ too.
For zero, two, three or four survivors apply respectively
[four marks](four-marks.md#theorem), [two columns](two-columns.md#theorem),
[one column](one-column.md#theorem) or
[the virtual four-set](virtual-foursets.md#theorem).
In each case a saving is impossible.

## Transferring the other exceptions

Thus $F\in L$ and $E_y\in F$, so $Q=E_y-z$ for some $z\in E_y$.
We can turn $F$ into a full Hilton–Milner class at $y$.

Keep the weights. Transfer the tight exceptions $Q+v$ other
than $E_y$ using the other colors at $Q+y=E_z$, exactly as in
[ordered repair](repair.md#ordered-repair). Each $v$ here is
outside $B$, so each tight palette has size $1+e(Q)$ and
cannot contain all $2+e(Q)$ or more names of $Q+y$. Thus all
required transfers succeed. Each dropped site contains $y$ and
is outside $F$. It also meets $E_y$ since every processed color
is in $L$. The lists of dropped sites are disjoint by ordered
repair. Replacing $F$ by the Hilton–Milner class at $y$ therefore
pays every drop and retains every old member of $F$ through $y$.
It also retains $E_y$.

If $z\ne x$, every transferred site contains $x$ and meets $E_x$,
so the original Hilton–Milner class at $x$ already has it.
That class is unchanged, contradicting [two unit centers](two-hm.md#theorem).
Hence $z=x$, as claimed.

Finally suppose two other distinct units $y,u$ have such classes.
They are distinct since the class at $y$ contains every site
through $y$ and a point of $T$ other than $u$, including sites
missing $u$ and not containing $B\setminus\{x,u\}$.
Move the Hilton–Milner center to $y$ as above, **using only the
class at $x$** to take the tight transfers. This is possible
even for all transfers $T+v$, $v\notin B$, together. They
intersect, and all old members off $y$ of the class at $x$
meet $T$ because they meet $E_x$. The drops are paid as before.
The untouched class at $u$ now has a common four-set
$B\setminus\{x,u\}$ containing the new center $y$, contrary to
the conclusion just proved. This finishes the theorem.
