# When the common four-sets contain erased centers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass saving for $1+e(S)$ on five-sets with six
positive points, take three unit centers $I$, with $T$ the
three remaining marks. Choose three maximal classes $F_i$
each having all its members off $i$ through a four-set $Q_i$
missing $i$. Suppose two have the same trace
$$
              I=\{a,b,c\},\qquad Q_a=Q_b=Q,\qquad Q\cap T=\varnothing .
$$
On $n\ge17$ points **this is impossible**. The trace $Q$ may
contain $c$. The third trace $R=Q_c$ may contain either or both
of $a,b$. We assume $R$ has an originally ordinary point.

Here and below maximality ensures all sites through $i$
meeting its trace are in $F_i$. This also gives distinct classes.
After the three erasures use $m=n-3$ ordinary points $U$
including $I$, and write $p=m-8$. There would be just
$p+2+W$ remaining names for the total weight $W$ on $T$.

## Transferring a group

We give the full transfer for the case $R\cap T=\varnothing$.
We also give it just for the group at $Q$ when $R$ meets $T$.
Every trace $X$ being processed is disjoint from $T$.
Group together the centers with trace $X$. The trace avoids
all members of its own group. The case of a single group with
all three centers already follows by
[simultaneous repair](joint-repair.md#result) and the
[compensated comparisons](three-compensated.md#comparing-opposite-sites).
So suppose $R\ne Q$.

Choose a name for the group at $Q$ as follows, always from
outside the three erased names. Write $L$ for the original
palettes.

* If $F_b$ misses $Q+a$, choose from $L(Q+a)$. The original
  demand is at least two, with one more if $c\in Q$. When
  $c\notin Q$, $F_c$ cannot serve $Q+a$ off its center.
  Indeed for every $i$ there are at least two marked leaves
  surviving [ordered repair](repair.md#exceptions-through-a-common-trace)
  since $Q_i$ contains an originally ordinary point. Thus
  [a different trace cannot serve this anchor off its center](distinct-traces.md#preserving-three-classes-while-transferring-exceptions).
  If $F_a$ serves $Q+b$, use just this one name for the pair.
  If not, take a separate name from $L(Q+b)$ for $b$.
* Interchange $a,b$ if needed to apply the preceding rule.
  If both classes serve both anchors, take a common name
  from $L(Q-u+a+b)$, where $u\in Q$. If $Q$ meets $R$
  choose $u$ in their intersection, and otherwise use $u=c$
  if $c\in Q$. In the remaining case use any $u$. If the
  chosen site contains $c$ it needs four names. Otherwise
  it needs three and cannot contain $R$, so $F_c$ is absent.

If $R$ also misses $T$, choose a name from $L(R+c)$ for $c$.
Again all erased memberships here are through their centers.

For every center $i$ give its chosen name to $Q_i+i$ and
to **every exception** of $F_i$. Drop any old use of these
names disjoint from an addition. This is exactly the
[directed transfer](joint-repair.md#transferring-the-exceptions)
within each group. In particular when a single name chosen
at $Q+a$ is used also for $b$, the arc $a\to b$ is available
because $F_a$ serves $Q+b$. Each part has one name. A drop
at $D$ from a part can be paid by the unit of some point of
that part in $D$ whose class missed $D$. This follows by
following the arc as in the cited proof. The underlying
membership used for a drop is always an original one.

### Separating choices at disjoint traces

Only the case when $R$ also misses $T$ needs comparison
between groups. If $R$ meets $Q$ the additions for the
two groups intersect. Suppose henceforth in this paragraph
that $R$ misses $Q$.

The palettes at $Q+i$ for $i=a,b$ miss the palette at
$R+c$. Otherwise a common name would serve all extensions
in the two lists consisting of each center and its surviving
leaves, by ordered repair applied separately to the original
cover. Each list has at least three marked points. Each
opposite trace contains at most two marks, and together they
contain at most three. Thus we could choose two different
leaves outside the respective opposite traces. This would
give disjoint sites with that name.

In particular mutual containment $i\in R,c\in Q$ is impossible
for $i=a,b$, since $F_i$ would serve both anchors by its
full pairs. For the common choice at $Q-u+a+b$ we also
ensure it differs from the choice at $R+c$. If neither $a$
nor $b$ belongs to $R$ the original sites are disjoint by
the choice of $u$. Otherwise at least one of $a,b$ lies
in $R$, and its own class misses $R+c$ by the disjointness
of the palettes just proved. This gives at least two choices
outside the erased names there.

## Opposite sites

First let $R$ also miss $T$. Ordinary sites have a name after
the transfer. Indeed all losses off centers have received
a name, and the transferred names at $Q_i+i$ persist.
Choose the indicated name there. If two such ordinary sites
agree, we can use **all** the indicated choices on that
site in forming $P(A)$, the ordinary names seen off $A$.
The [core bounds](three-compensated.md#bounds-on-ordinary-names)
still apply, since the sites with each name still intersect
and every site is covered. For labeling on nonsmall faces
choose just one name, in the enlarged lists.

Every shortfall at a marked site is at a single mark $t$
with an ordinary trace $X$ equal to $Q$ or $R$. At a
shortfall of $\delta>0$ let $b_0$ be the number of erased
exceptions there and $d$ the number of genuinely new names
given there. No other trace can give an exception there.
A drop from another group may occur, but is paid within
that group. Hence $b_0-d\ge\delta$. Let $J$ be the union
of the parts containing the $b_0$ centers. The chosen names
at $X+i$ for $i\in J$ are in the remaining palette at $X+t$.

At a site $D$ containing $J$, disjoint from $X+t$ and
meeting $T$, we have at least $\delta$ extra names **unless
there is an erased exceptional membership there**. Indeed
all $b_0$ units are spare and at most $d$ drops can be
charged to the parts in $J$, as in
[the original accounting](joint-repair.md#extra-names-opposite-a-shortfall).
No such exception at $D$ is possible with two marks of $T$.

Here is the [compensated comparison](three-compensated.md#comparing-opposite-sites)
without a common $H$. **Every double-mark site is intact**
since neither trace meets $T$. In the notation there, take
a four-set $X$ opposite a triple $B$ with $P(X)=P(B)=C$.
For any $t$ we have $|C|+|V_t(X)|\le |K_t(B)|$. If the
column falls short by $\delta>0$, $B$ contains its own
witness set $J$ because all choices at $X+i$ for $i\in J$
occur in $V_t(X)$ and hence are absent from $C$. So $K_t(B)$
has size at most $p+1+w_t-\delta$, giving $|C|\le p$.
This bound holds for a full column directly.

For two disjoint four-sets $X,Y$ with a common
list of size at least $p$, a shortfall at $X+t$ gives
$J\subseteq Y$. For $s\ne t$ the site $Y+s$ must have a spare
name unless it has an erased exceptional membership.
In the latter case $Y$ is the other trace, and that exception's
chosen name on $Y+j$ belongs to $Y+s$. It is excluded from
$P(Y)=P(X)$, so $j\in X$. This is precisely the forbidden
mutual containment for two disjoint traces. Thus $Y+s$
has a spare name, contradicting the intact bound from **any**
triple of $X$. No restriction on a triple of $X$ is needed.
Thus at tight pairs all columns are full, and the signs and
remaining ordinary bounds are now
those of [three marks](three-marks.md#what-is-needed-from-the-marked-sites),
giving the contradiction.

## When the third trace meets a retained mark

Here use just the transfer at $Q$. If $R$ contains all three
marks of $T$, first
[keep just the survivors](repair.md#keeping-the-surviving-exceptions)
at $c$. As in [the distinct-trace proof](distinct-traces.md#preserving-three-classes-while-transferring-exceptions)
this preserves the required conditions at $a,b$. In every
case erase $F_c$ and its unit as well.

* If $R=Z+t$ with $Z$ an ordinary triple, we may omit all
  one-mark entries in column $t$ extending $Z$, and the two
  double-mark entries at $Z$ using $t$.
* If $R$ contains two marks, say $1,2$, we may omit all
  double-mark entries with marked part $12$. One site
  with all three marks loses at most one name.
* With three marks in $R$ only two sites with all three
  marks can lose one name each, at the leaves $a,b$.

At all required sites with one or two marks the transfer
at $Q$ has the compensation property in full, since all
exceptions of $F_c$ there are omitted. In the first case
the [compensated proof](three-compensated.md#comparing-opposite-sites)
applies with $t=3$ after relabeling. There is no need for
$Z$ to avoid the centers here. Each four-set has a triple
different from $Z$, and on those triples every column is
intact. The only requirement on the compensating set $J$
is that it avoids $Q$.

In the other cases use columns one and two in that proof
with all their double-mark comparisons present. For two
four-sets choose either of these indices different from the
index of a shortfall to force a spare name on the other side.
At equal lists of size $p+1$ on two triples, both of these
columns would force the additional name on both sides of a
tight extension, impossible. The ordinary bounds allow the
stated losses at sites with three marks. This completes the
proof.
