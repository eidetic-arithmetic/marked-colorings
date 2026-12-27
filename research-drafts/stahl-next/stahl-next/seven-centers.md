# Moving centers among seven marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass saving for $1+e(S)$ on $n\ge15$ points
with seven positive weights, let $a,b$ be distinct units
centering maximal Hilton–Milner classes. Among the other unit
marks **at most two** can center classes whose exceptions all
contain a common four-set. In fact they must be inside the
same six-point block as $a,b$, and each can replace a different
one of the centers $a,b$. The five other weights are arbitrary.

In particular, with [one triple mark and six units](triple-units.md#result)
in a first failure we must have **exactly one** unit
Hilton–Milner center, and at least four other units assigned
classes with a common four-set of exceptions.

Use maximal classes throughout. Write $H_a,H_b$ for the two
Hilton–Milner classes. By [exchange](thin-three.md#six-point-blocks-of-unit-centers)
their blocks are made of positive points, and unless they agree
each omits the other's center. In the latter case the two
exceptions coincide, say at $E$. If $E$ contains a unit, exchanging
it for $a$ preserves the whole palette by [repair](repair.md#one-exception),
impossible for $H_b$.
If there is no such unit, the assertion about other unit centers
is vacuous.

Thus assume a common block $B=T+a+b$, with $|T|=4$.
Write $r$ for the seventh positive point, $E_i=B-i$ and
$$
                 P(E_a)=P(E_b)=L,\qquad P(E_i)\subseteq L
                 \quad(i\in B).
$$
These statements use repair with the full palettes $P$. We
have equality at every unit $i\in B$. At a further unit $v$
suppose a class $F$ has all exceptions through a four-set $Q$
off $v$. By maximality it contains all sites through $v$
meeting $Q$. We may assume $F$ has at least two exceptions
by [the bound on three centers](triangle-omissions.md#seven-positive-points),
so $Q$ is unique. Two distinct such centers use distinct
classes since the full pairs through one center include sites
avoiding the other and missing its prescribed four-set.

## The seventh point

First suppose $v=r$. Then $F\notin L$. Otherwise both $T+a$
and $T+b$ are exceptions, forcing $Q=T$. The site $T+r$ has
at least $w+2$ names for $w=e(T)$, including neither $H_a$
nor $H_b$, whereas $L$ has exactly $w+2$ names including both.
A name of $T+r$ outside $L$ can take both exceptions. These
are the only possible surviving leaves after
[ordered repair](repair.md#exceptions-through-a-common-trace),
a contradiction.

Erase $H_a,H_b$ and the units at $a,b$. Only $T+a,T+b$
may fall short, with identical remaining palettes of size $w$.
Use the usual demands for $T$ and $r$, **adding one** whenever a
site avoids $T$ and contains just one of $a,b$. The two classes
missed each such site.

### Repair at the seventh point

Erase $F$ and the unit at $r$ by ordered repair, starting with
all tight exceptions for the demands just specified. No deficient
site $T+a,T+b$ belongs to $F$, and no drop through $r$ affects
either site. Each surviving $Q+i$ contains the whole palette of
$Q+r$ before deleting $F$.

Outside $T$, a leaf $i$ decreases demand by at least one
compared with $r$, except when $Q$ misses $B$ and $i=a,b$.
Indeed $r$ contributes a unit and the extra demand can
increase only in that case. Thus the possible failures of the
extra demand are confined to $Q+a,Q+b$ for $Q$ outside $B$.
Both still have the ordinary demand. Keep a name $h$ of
$Q+r$ other than $F$ there and on every survivor. Such a name
exists and cannot be dropped since every addition meets $Q+r$.

At the leaves in $T$, write $q=|Q\cap T|$.

* If $q\ge3$ there is at most one survivor. For $q=3$ use
  the [last repair](repair.md#exceptions-through-a-common-trace)
  with the point of $Q$ outside $T$. The alternative site
  contains $r$ and meets $T$, so its demand exceeds the
  survivor's by one. It cannot be either deficient site.
* If $q=2$ the losses lie among [two omissions](two-omissions.md#theorem).
  If $q=1$ use [three omissions](three-omissions.md#theorem).
* If $q=0$ any survivors in $T$ have $h$, with $Q+r$ ordinary.
  Use [the virtual four-set](virtual-foursets.md#theorem)
  for all four, [one column](one-column.md#theorem) for three,
  [two columns](two-columns.md#theorem) for two. For one,
  last repair works again, since replacing a point of $Q$
  by $r$ adds a unit and the new site meets $T$. This cannot
  remove $h$ at $Q+r$ since the repair color is absent on
  the survivor.

With no remaining losses in these cases use
[four marks](four-marks.md#theorem). We justify next why these
arguments all apply with the two deficits at $T+a,T+b$.

### Recovering the singleton bounds

Let $V$ consist of the $N=n-6$ points outside $B$, including
$r$. The remaining $n-9+w$ names give ordinary demand on $V$.
At $X+a,X+b$ for a four-set $X$ of $V$ they give two names
with the sole possible exception $X=Q$ just discussed.
These sites together with the five-sets of $V$ avoid the
common $w$ names on $T+a,T+b$, leaving $N-3$ names.
After deleting a point $y\in V$ they avoid the $w+1$ names
on $T+y$, leaving $N-4$ names. Indeed the repairs above
leave no deficiency with four points of $T$ except at $T+a,T+b$.

By [two columns with one exceptional trace](two-hm.md#two-columns-with-a-name-lost-at-each-point)
some one of the $N-3$ names is unused on the five-sets of $V$.
Avoid it on both columns, using the second choices. Any entry
having just one choice has $h$ which occurs on $Q+r$ in $V$.
Choose freely on ordinary sites with both $a,b$, retaining $h$
on $Q+r$ in every case where needed.

Now after **any** ordinary singleton deletion there are at most
$N-4=m-6$ actual ordinary choices, with $m=n-4$. At $a,b$
this follows from the choice just made, elsewhere from $T+y$.
This is precisely the use of the sites with all four marks in
the four-mark proofs, as in [the original two-center argument](two-hm.md#returning-to-four-marks).
For the virtual site $Q$ only deletion of $r$ can gain a name
by counting $h$ there, as allowed in that proof. In the
Schrijver arguments count the two deficient sites as having no
name in the specified list. Every site disjoint from one of them
is ordinary and already has a name in the list. Thus in all
cases the price is $n-8+w$, one more than available.
This excludes $v=r$.

## Centers inside the block

Now take $v\in T$. We first show $F\in L$. Otherwise $Q$
avoids $B$, since $F$ serves neither $E_a$ nor $E_b$ and
contains every site through $v$ meeting $Q$. Erase the two
Hilton–Milner classes and units as before. The deficits at
$E_a,E_b$ are both paid by erasing the unit at $v$, provided
we do not drop a name there. Indeed $Q+v$ misses $E_v$, so
every color used in ordered repair is outside $L$.

The four remaining marks are $T-v+r$. If $r\in Q$ the
survivors lie among three omissions. Otherwise use the same
four-set arguments as for $q=0$ above. With a single survivor
$Q+i$, if $i\in T-v$ the last addition itself meets both
$E_a,E_b$. If $i=r$, the alternative site $Q-u+r+v$ for
$u\in Q$ misses $E_v$, so the last repair color lies outside
$L$ again. This proves $F\in L$.

Thus $E_v\in F$ and $Q=B-v-z$ for some $z\in B-v$.
Suppose $z$ differs from $a,b$. Transfer all tight exceptions
$Q+i$ with $i$ outside $B+r$ by ordered repair at $Q+v=E_z$.
Their demands are strictly smaller. Neither $H_a$ nor $H_b$
changes since all additions contain both $a,b$ and meet both
exceptions. Every dropped site contains $v$ and meets $E_v$
since the processed colors lie in $L$.

Erase all three classes $H_a,H_b,F$ and their units. The only
possible deficits are
$$
                    E_a,\quad E_b,\quad E_v,\quad Q+r .
$$
Apply [the six omissions](triangle-omissions.md#theorem)
with $H=\{a,b,v\}$, $3=z$, $4=r$ and $1,2$ the other
two marks. The first three deficits use $1,2,3$ and a pair
of $H$, the last uses $1,2,4$ and $a,b$. A site required to
have an extra name has $r$, just one point of $H$ and three
originally ordinary points. It belongs to none of the erased
classes. In particular if it contains $v$ it misses $E_v$,
so cannot suffer a drop either. Thus the extra demand holds
and the price is one too high.

### Moving either center

We have proved $z\in\{a,b\}$. Say $z=a$. Move $H_a$ to $v$
as in [the six-mark proof](moving-hm.md#transferring-the-other-exceptions).
More precisely give the old color $H_a$ every exception $Q+i$
of $F$ other than $E_v$, including $Q+r$ if present.
All old members of $H_a$ off $v$ meet $Q$, since a site through
$a$ must meet $E_a=Q+v$. Drop the members disjoint from the
additions. They contain $v$, meet $E_v$ and were outside $F$.
Replacing $F$ by the full Hilton–Milner class at $v$ pays
these drops, keeps $E_v$ and all old members through $v$.
Complete the changed classes to maximality. The weights and
all other classes are unchanged.

If $t$ is another such unit center in $T$, its omitted point
$z_t$ must now be in $\{b,v\}$ as well as $\{a,b\}$.
Thus $z_t=b$. Any two further centers in the block therefore
omit distinct members of $\{a,b\}$, proving the result.
