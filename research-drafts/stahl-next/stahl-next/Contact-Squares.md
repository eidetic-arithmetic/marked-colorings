# Two successive contacts force a second meeting

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Contact arrays](Contact-Arrays.md) · [Full central band](All-Band-Contacts.md)

## Result

Assume $q+r=n+1$ in the [actual marked setting](Opposite-Slices.md#two-distances).
Use any shortest four-unit interval, oriented with offsets
one. Work inside a face of internal choices lying in the band
$|2p-q|\le4$. Use the [directed contacts](Contact-Arrays.md#a-directed-graph)
there. A contact is pure if both targets are clean.

**In every directed walk of two edges the singleton contact
is pure. The pair contact too is pure unless its reading
is $PQ$.** The two steps use four distinct points and
there is always another directed walk of two edges with
the same ends, using the same two arrivals in reverse
order. At every meeting of two contacts all internal
and exterior lists read exactly on the entire exterior
slice, with [the three remaining readings](Contact-Arrays.md#what-the-whole-exterior-slice-reads).

In particular a walk of three edges requires $r=3$ and has readings
$ab,b,bc$, with $a,b,c$ consecutive in the four-cycle.
At most one of its edges can be impure. We will describe
the exact configurations on the four intermediates when
the pair contact is impure. All the assertions about two
steps need only that the vertices used, including the
four intermediates when the ends have distance two, lie
in the band.

## Notation and the possible targets

Write a walk as
$$
           u\longrightarrow x=u-i+j
             \longrightarrow v=x-k+l .
$$
Reverse and apply the internal antipode if necessary so
$u,-x$ read a singleton $a$ and $x,-v$ the pair $a\rho$.
Write $N_i$ for the natural list of any internal point
$i$. Use the [two-edge notation](Contact-Arrays.md#two-consecutive-edges):
the gain extras at $u,-x$ are $\alpha,\beta$, and the
loss extras at $x,-v$ are $\gamma,\delta$. On the
internal cells the changes are
$$
\begin{array}{c|c|c}
 & \text{ordinary target step} & \text{other step} \\ \hline
 u\to x &
 N_i\sqcup N_j\sqcup\{\rho\} &
 -x\to -u\ \text{replaces }\alpha\text{ by }\beta \\
 -v\to -x &
 N_k\sqcup N_l\sqcup\{\rho\} &
 x\to v\ \text{replaces }\delta\text{ by }\gamma .
\end{array}
$$
Here $\alpha\in N_j+\rho$, $\delta\in N_k+\rho$.
The names $\rho,\beta,\gamma$ are the three unused
names outside the internal and exterior lists. On the
four original residual names $L,P,R,Q$, the reading at
$-u$ and any error there take one of these forms.

* If $\alpha=\rho$ then $-u$ is clean at $a\beta$.
* If $\alpha\in N_j$ then $-u$ reads $a\rho\beta$
  with an omission of $\alpha$ on $j$.

Indeed $\beta$ is a residual name. Otherwise the second
case would give two errors, and the first a static
surplus at a singleton, impossible by the
[error table](Ten-Coordinates.md#central-cube). Here and
below we can use that table at contact targets even
on the extra ranks by [separation](All-Band-Contacts.md#separation-across-an-exceptional-vertex).

Similarly the pair contact has these possibilities.

* If $\delta=\rho$, either $\gamma=a$ and $v$ is clean
  at $\rho$, or $\gamma$ is static and $v$ reads
  $a\rho=PQ$ with an omission of $\gamma$.
* If $\delta\in N_k$, then $\gamma=a$ and $v$ reads
  $\varnothing$ with a surplus of $\delta$ on $k$.

In fact $a\beta$ is an allowed pair even when $-u$ has
an omission. Otherwise make one exterior step at $-x$,
which gains $\beta$. Avoid the point of $K$ carrying $a$
if there is one and the point of $V$ carrying the fourth
residual name if there is one. These are the only two
residual names possible on those lists, by the three
unused names and their values at $-x$. The step exists
since $m\ge2$. The new vertex has residual reading
$a\beta$, correct internal lists, and $2s$ changes on
the static names. A prohibited pair gives excess four
to the opposite original four-unit endpoint at distance
below $q$, since the internal distance was at most $q-2$.
This is impossible.

## A singleton contact in a walk is pure

Suppose $\alpha\in N_j$. Then the triple $a\rho\beta$
is either $LPQ$ or $RPQ$, and $a$ belongs to both
allowed pairs $a\rho,a\beta$. Consequently after
interchanging the endpoints of the original interval
if needed,
$$
                  a=P,\quad \{\rho,\beta\}=\{Q,R\},
                  \quad j\in J .
$$
The last assertion uses the [leaf orientation](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)
of $RPQ$ with a list omission.

We cannot have $\delta\in N_k$. If $j=k$, the reading
at $v$ is empty with a surplus on a point absent also
at $u$, yet $u,v$ are equal or adjacent. If $j\ne k$,
compare $-u$ with $v$. The three reading differences
and both errors on points of unchanged membership give
excess five at distance below $q$. Indeed $j$ is present
at both, $k$ absent at both, and $u\ne v$. Both cases
are impossible.

Thus $v$ reads $\rho$ cleanly or $a\rho$ with one
static omission. In either case $E(u,v)=2$, so $u,v$
are at distance two and all four exchanged points are
distinct. Every path of two steps between them is full
and changes only distinguishing names.

Take $w=u-i+l=v-j+k$. On $u\to w$ the losses are
$N_i$, by the full step $u\to x$. On $v\to w$ the
gains are $N_k$ together with $a$ or with the static
name $\gamma$, respectively, by $v\to x$. Consequently
$w$ is clean at $a\rho$ or has reading $a$ with a
surplus on $j$. Indeed the distinguishing
gains from $u$ are $N_j,N_l$ and $\rho$. An omission
on $N_l$ would require a surplus too, since there are
$s+1$ gains. Thus the extra gain from $u$ is $\rho$
or one name of $N_j$.

A surplus on $j$ with $a=P$ would be exceptional,
requiring rank $m-1$. But $v=w-k+j$ then has rank
$m-1$ or $m$, incompatible with clean $\rho\in\{Q,R\}$
or a static omission by the [low-rank table](All-Band-Contacts.md#the-extra-ranks).
Thus $w$ is clean at $a\rho$.

Now $w\to v$ is a contact. Its loss extra at $-v$
is still $\rho$, determined by the exterior steps at
$-v$. The step $w\to v$ loses $a$ or the static $\gamma$
beyond the natural changes. The distinct change set
from $-v$ to $-w$ consequently either gives a clean $a$
or an empty reading with a surplus on the departure.
Indeed keeping the static change as well as introducing
a list error would give two errors. The empty reading
is impossible next to $-u$, whose triple differs by three
bits and whose omission on $j$ is off the step $-u\to-w$.
Thus $u\to w$ is a contact too. But the fixed extra
$\alpha$ at $u$ is on $j$, outside its change set
on $u\to w$. This proves the contradiction.

## The second meeting and the pair contact

We have $-u$ clean at $a\beta$, and $-v$ clean at
$a\rho$. These two positions are at distance two
because the readings differ by two bits. In particular
the four exchanged points are distinct, and the
[exterior slice formula](Contact-Arrays.md#what-the-whole-exterior-slice-reads)
is now exact without an internal exception.

Consider the grid
$$
            w_{ht}=u-h+t,\qquad h\in\{i,k\},
            \quad t\in\{j,l\}.
$$
On the opposite side all steps from $-u$ through this
grid to $-v$ are full and use only distinguishing names.
By [the two-step grid calculation](One-Step-Faces.md#three-readings-on-six-free-points)
each $-w_{ht}$ is either clean at $a$ or has an omission
at a pair, necessarily $PQ$. If any such omission occurs,
the pair is $a\rho$ or $a\beta$.
Whenever $-w_{ht}$ is clean at $a$ we have a contact
$u\to w_{ht}$. Thus the new target $w_{ht}$ reads
$a\rho$ cleanly or $a\rho\beta$ with an omission on
$t$. To see this, the extra at $u$ is fixed at $\rho$,
and the step from $-w_{ht}$ to $-u$ makes the natural
changes plus $\beta$. The triple is impossible next to
$v$. Its omission on $t$ is off the step, and the
alternative readings at $v$ are a singleton, a pair
with a static omission or the empty reading with a
surplus. Even if the surplus cancels one moving change,
the step bound fails. So $w_{ht}$ reads $a\rho$,
giving a second contact $w_{ht}\to v$.

We claim $-w_{il}$ is clean at $a$. Indeed from $-v$
this step removes $k$ and adds $j$, so it loses $\rho$
by the known cell $-x$. An omission at $-w_{il}$ thus
requires $a\beta=PQ$. In that case $-w_{kj}$ is clean
at $a$. The step to it from $-u$ removes $j$ and adds
$k$, hence loses $\beta$ by $-x$, and $a\rho\ne PQ$.
So $w_{kj}$ is clean at $a\rho$ by the preceding
implication. This excludes a surplus on $k$ at $v$,
since the step $w_{kj}\to v$ leaves $k$ unmoved. A
static omission at $v$ would require $a\rho=PQ$.
Consequently $v$ is clean at $\rho$.

Now $E(u,v)=2$. The same calculation from $u$ as for
$w=u-i+l$ above gives $w_{il}$ clean at $a\rho$ or
reading $a$ with a surplus on $j$. Here $a\in\{P,Q\}$,
so a surplus would be exceptional, impossible opposite
an omission. A clean $a\rho$ gives the contact
$w_{il}\to v$. Since $v$ is clean at $\rho$, the other
target $-w_{il}$ can only be clean at $a$ or have an
empty reading with a surplus, as in the preceding
section. Again an omission is impossible. This proves
the claim and gives $w_{il}$ as the promised second
meeting.

We record the other row when the pair contact is impure.

### A static omission at the end

Here $a\rho=PQ$. Both $w_{kt}$ are also clean at
$a\rho$. Indeed $E(u,v)=2$, so all steps from $u$ to
these intermediates are full. By the known row $w_{it}$
they gain $N_t+\rho$. Of the distinguishing losses
$N_i,N_k,\gamma$, they can only lose $N_k$. Otherwise
there is a surplus on $k$ and a second error. Thus
$w_{kt}\to v$ is a contact, giving a clean $a$ at
$-w_{kt}$ since the extra at $-v$ is $\rho$ and a
static change cannot coexist with a list error. All
four intermediates are meetings.

### A surplus at the end

Here $\delta\in N_k$, and the reading at $v$ is empty.
Neither $w_{kt}$ can be clean at $a\rho$. The step to $v$
would change both $a,\rho$ and introduce the surplus
on the unmoved point $k$, beyond the step bound.
By the implication proved above, neither $-w_{kt}$ is
clean at $a$.

Thus $-w_{kt}$ has a pair reading with an omission.
From $-v$ the step to it removes $i$ and adds the other
arrival $t'$ of $j,l$. It gains precisely $N_{t'}$
by the two known meetings. Consequently it cannot gain
$\beta$. The pair is $a\rho$, proving $a\rho=PQ$, and
the omission is on $k$ since all step changes are
distinguishing for $-v,-u$.

In fact
$$
   w_{kt}:\ \varnothing\text{ with surplus }\delta,
   \qquad -w_{kt}:\ PQ\text{ with omission }\delta .
$$
For the first vertex, the step from $u$ can gain only
from $N_t+\rho$, by the clean meeting $w_{it}$. Its
reading is contained in $a\rho$. A clean vertex could
only be $a$ or $a\rho$, and $a$ is ruled out by the
omission at its exact antipode. An error can only be
on $k$ or $t$, since losing the whole $N_k$ exhausts
the loss bound and there is no off-step nonresidual
gain available. Both points are unmoved on the step
to $v$, so the error is the same surplus of $\delta$
as at $v$. An erroneous singleton in $PQ$ would be
exceptional, with a clean antipode. The exact antipode
test now forces the empty reading and the very same
erroneous name on the other side, since distinct errors
would cancel both reading differences.

## Three contacts

If the readings of three successive edges were
$a,ab,b$, both singleton contacts would be pure.
The ordinary reading before the first edge on the
opposite side is thus $ac$ and the one after the last
edge is $bd$, where $c$ and $d$ are the respective
other neighbors of $a$ and $b$ on the four-cycle.
These are four distinct names. But the changes of
readings between successive terms of
$$
                         ac,\ a,\ ab,\ b,\ bd
$$
all lie in the component's [three unused names](Contact-Arrays.md#two-consecutive-edges).
Indeed all steps giving those changes are internal cells
of the contact arrays. This is impossible. The alternating
sequence left is $ab,b,bc$, so among its distinct pair
contacts only one can have reading $PQ$.

If $r\ge4$ there is **no walk of three edges**. In the
only remaining sequence $ab,b,bc$, either the first or
the last contact is pure. The first gives reading $a$
on the opposite side at the start, paired there with
$bc$ at the end. The last gives reading $c$ on the
original side at the end, paired with $ab$ at the start.
Either is a three-bit difference with exact lists at
distance at most three, below $r$.
