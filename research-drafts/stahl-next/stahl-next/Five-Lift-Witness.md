# Singleton centers force four points of the support

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take the [eleven-point profile](Five-Lift-Eleven.md#theorem)
at sixteen, with marked double entry $d$, $Q=P-d$ and $v$
the remaining point of $Y$. Suppose a family $F$ has singleton
core $u$ on restriction to $Y$. Thus $u$ lies in $Q$ or equals $v$,
as $s_d=e_d-1=0$. **Every member of $F$ missing $u$ consists of
a four-set in $P$ and one point of $X$.**

In particular a mixed site $S$ meeting $X$ at least twice can only
receive singleton families at their centers. If its part in $P$
is $T$ and the site avoids $v$, it needs at least
$1+e(S\cap X)+w(T)$ names among the four ordinary names and the
$3+e(X)$ row and absent names. Here $w(T)$ indicates $d\in T$.

For each singleton family at least one such exception exists, since these
[families cannot be stars](heavy.md#theorem). For example an
exception $T+i$ at $v$ forces every admissible $E+v$ for a
four-set $E\subseteq P\setminus T$ to use at least $1+w(E)$
ordinary names.

## Testing for the missing center

Suppose there is an exception with at most three points in $P$.
Extend its part in $P$ to a triple $T$ missing $u$. Call a site
admissible if it contains none of the three rows. Every admissible
site $A$ on $P$ needs $1+w(A)$ ordinary names. Impose these
additional demands.

* At $u\in Q$ each admissible site through $u$ on $P$ avoiding $T$
  needs at least $2+w(A)$ ordinary names. It misses the exception,
  so the singleton family $F$ at $u$ cannot serve it.
* At $u=v$ each admissible $A=E+v$ with $E$ a four-set on $P$
  avoiding $T$ needs at least $1+w(A)$ ordinary names. Indeed
  the exception omits $v$ too. The singleton families can supply
  at most $e(E)-w(E)+e_v$ names.

For any of the [matchings after a deletion](Five-Lift-Eleven.md#theorem)
of $y\in Q$, every ordinary name $k$ must occur on a full choice
using **exactly** its ordinary lower bound $1+w(A)$. Otherwise
one could trim $k$ away everywhere. When $y=d$, for each two
names there must be a full choice using neither, since otherwise
we could trim each palette to one of these two.

These conditions contradict disjointness. Hence any exception has
at least four points in $P$, and it must meet $X$ by the original
singleton condition. This proves the theorem.

## Finite proof of the contradiction

Run `leancap-run python3 -B Five-Lift-Witness.py` with python-sat
1.9.dev27. The [checker](Five-Lift-Witness.py) uses the eleven
points $0,\ldots,10$, with $d=10$. The rows are
$012d,345d,6789$. To represent $T,u$ up to permutations it suffices
to record whether $T$ contains $d$ and, in each row, its size of
intersection with $T$ and whether it contains $u$. The first
two rows can be exchanged. The remaining points in each row
can be permuted arbitrarily. Require at least one representative
and impose its corresponding extra demands conditionally.

Choose actual membership bits on all admissible sites of $P$
and, for the second test, all admissible $E+v$. Disjoint sites
may never share a name. Relabel the four names to put the first
two on $01367$ and its complement in $Q$, respectively. The site
$1367d$ is disjoint from that complement and needs two names,
so we can prescribe the third there. Use the
[subset encoding and propagation replay](Five-Lift.md#the-finite-test)
for all bounds, negating bits for upper bounds. Over the 1,917
matchings require the witnesses of the preceding paragraph. A
witness bit for $k$ forces membership of $k$ and an upper bound
of $1+w(A)$ there. A witness for a pair of names forces absence
of both.

| Center | Representatives | Clauses | Checked additions |
|---|---:|---:|---:|
| In $Q$ | 25 | 34,000 | 4,925 |
| $v$ | 10 | 57,902 | 118,688 |
