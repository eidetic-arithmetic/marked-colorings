# The first four-unit interval cannot close against the first three-unit interval

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[First excess](First-Excess.md) · [Signed lists](Signed-Intervals.md) ·
[One exchange below its weight](Edge-Deficit.md)

## Two distances

Suppose there is a saving on $KG(2n,n-1)$ at demand $1+e(C)$,
with nonnegative integral weights of sum $W$ and $W+3$ names.
Equalize the point weights to $s$ by adjoining stars. Take any
[monotone complementary extension](Cut-Paths.md#an-integer-inequality-on-every-path)
with palettes $P$ on the middle layer. For Johnson distance $d$
and Hamming distance $D$ put
$$
               E(X,Y)=D(X,Y)-2s d(X,Y).
$$
Equivalently subtract the weight of the symmetric difference
before equalization. We have $E(X,Y^c)=3-E(X,Y)$.

Let $r$ and $q$ be the least distances at which $E$ reaches
at least three and at least four respectively. Both exist by
complementation and [the edge deficit](Edge-Deficit.md#result).
We have
$$
             3\le r<n/2,\qquad r+1\le q\le n-1.
$$
Indeed the [first inequality](Strict-Half.md#strict-localization)
holds already for binary labels, and one edge has excess at most one.

**The two distances satisfy**
$$
                      q\le2r-2\quad\Longrightarrow\quad r+q<n .
                                                               \tag{1}
$$
For example if $n=2r+1$, no pair at distance $r+1$ has
excess four. In particular **every shortest three-unit interval
then has full common lists throughout both endpoint arrays**, by
[the additive array formula](Signed-Intervals.md#an-additive-array-of-exterior-distances).
More generally if $n\le3r-2$ and some such list is short,
then $r+1\le q<n-r$.

We first give a general obstruction to an interval on which
all complementary choices achieve the baseline distance.

## Propagation along a connected set of choices

Partition the ground into blocks of sizes $2m,2r$, with
$m+r=n$. Fix one $r$-set $K$ in the second block, writing
$V$ for the remaining $r$ points. Write $\bar C$ for
complementation in the first block. We abbreviate $C\cup K$
to $CK$.

Suppose a nonempty connected collection of $m$-sets $C$ in
the first block is closed under $C\mapsto\bar C$. Suppose
there are $2m$ disjoint lists of $s$ names, one per point
of that block, whose readings at $CK$ give the corresponding
membership indicators, allowing fixed sign changes. Suppose
all other readings at $CK$ are constant over the collection.
This is impossible. This obstruction uses only the binary
edge bound and oppositeness at complements.

Indeed at $CV$ the lists give the same readings as at $CK$
and **every other name changes**, by complementing $\bar C K$.
The distance is $r$ and the excess is three. Thus for any
$a\in K,b\in V$ the first exchange
$$
                          CK\longrightarrow C(K-a+b)
$$
changes $2s+1$ names, all outside the lists, by the
[first-exchange property](First-Excess.md#the-first-and-last-exchanges).
At fixed $a,b$, adjacent choices of $C$ already spend $2s$
changes on the lists. Their two first-exchange sets have
equal size and symmetric difference at most one, so coincide.
Connectedness makes them identical at $C$ and $\bar C$.
But the first exchange at $\bar C$ complements to the last
exchange at $C$. This contradicts positivity of $a_{ab}$
in the same first-exchange property.

## Endpoint lists at four units

Assume $q\le2r-2$ and $m=n-q\le r$. Take $X,Y$ at
distance $q$ with $E(X,Y)\ge4$. Put
$$
 I=X\setminus Y,\quad J=Y\setminus X,\quad K=X\cap Y,\quad
 V=(X\cup Y)^c,\quad U=P(X)\triangle P(Y).
$$
Here $|I|=|J|=q$ and $|K|=|V|=m$. Every first step toward $Y$
leaves distance $q-1$ of excess at most three. Hence
$E(X,Y)=4$, every first and last step is full, and its
changes belong to $U$. In the
[signed notation](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
write their sets of changes as
$$
             S_{ij}=D_i\sqcup G_j,\qquad
             T_{ij}=H_i\sqcup E_j\qquad(i\in I,\ j\in J).
$$
Here $D_i,H_i$ lie in $P(X)\setminus P(Y)$ and $G_j,E_j$
in $P(Y)\setminus P(X)$. We keep the letter $E_j$ for the
loss list at $Y$.

For different rows and different columns the first and last
sets of changes are disjoint. Otherwise the excess at distance
$q-2$ would be $4-2+2|S_{ij}\cap T_{lh}|\ge4$. Consequently
$A_i=D_i\cap H_i$, $B_j=G_j\cap E_j$ are disjoint lists
of size at most $s$ by the same row and column comparisons
as at [three units](Signed-Intervals.md#an-additive-array-of-exterior-distances).
Write $u_i=s-|A_i|$, $v_j=s-|B_j|$. The two vertices
$X-i+j,Y-j+i$ have excess $4-2(1+u_i+v_j)$ at distance $q$.
Complementing the second gives
$$
                         1+2u_i+2v_j
$$
at distance $m\le r$, where the excess is at most three.
Hence some list has size $s$. The
[full-list comparison](Signed-Intervals.md#one-full-list-centers-both-endpoints)
uses only full first and last steps and applies unchanged.
Thus $z(X),z(Y)$ are in $\{0,1\}$, where $z(Z)=|P(Z)|-sn-1$.
Here they are equal by even distance. Complement both vertices
if necessary to make both offsets zero. Now
$$
                      |G_j|=|H_i|=s+1.
$$
Any two distinct $G$-lists meet, by comparing first steps in
the same row, and any two distinct $H$-lists meet by comparing
last steps in the same column.

## Two opposite middle choices

Consider all $q$-sets $C\subset I\cup J$ with
$$
              q-r+1\le p=|C\cap J|\le r-1.
$$
There is at least one rank and both $p,q-p$ are at least two.
Put $F_C=P(X)\triangle P(CK)$. The two shorter intervals
have excess at most two each, so
$$
                      F_C\subseteq U,\qquad |F_C|=2sp+2.
$$
In particular $|F_C|+|F_{\bar C}|=|U|$. We also have
$$
 \begin{array}{ll}
 S_{ij}\subseteq F_C        & (i\notin C,\ j\in C),\\
 T_{ij}\cap F_C=\varnothing & (i\in C,\ j\notin C).
 \end{array}                                                     \tag{2}
$$
For the first compare to $X-i+j$. At distance $p-1$ the
excess is $1+2|S_{ij}\setminus F_C|$, at most two. Use the
comparison from $Y$ for the second.

The sets $F_C,F_{\bar C}$ meet in at least one name. Choose
$j\in J\cap C,h\in J\setminus C$ and use $G_j\cap G_h$
in (2). Also at least one name belongs to neither, from
$H_i\cap H_l$ with $i\in I\cap C,l\in I\setminus C$.
Writing $b=|F_C\cap F_{\bar C}|$, the distance between the
readings at $CK,\bar C K$ is
$$
                           2sq+4-2b.
$$
Complementing the latter vertex gives a pair at distance
$m$ with excess $2b-1$. It follows that $b\le2$
and that $b=2$ is possible only for $m=r$.

### Equal losses and gains

One side of the common lists has size $s$ throughout, since
$u_i+v_j\le1$. Suppose first that all $B_j$ have size $s$.
By (2) they are present exactly for $j\in C$ in the actual
palette at $CK$. At fixed $C\cap I$, exchanging two points
of $J$ spends $2s$ changes on these lists. Both palettes
have the same parity by the size of $F_C$. Hence the other
names are unchanged and the exchange gains and loses $s$
names each. Its two capacities force $0\le z(CK)\le1$.
Such an exchange exists at every $C$. When the $A_i$ have
size $s$ throughout, use an exchange inside $I$ instead.
The parity is that of $X$, so in either case $z(CK)=0$.

Thus $F_C$ contains $sp+1$ losses and $sp+1$ gains. On
each side separately the two counts for $C,\bar C$ add
to $sq+2$, the size of that side of $U$. A name from the
$H$-lists is missing from both on the loss side, so there
is a **common loss** as well as the common gain already
found. Hence $b=2$ and $m=r$. There is exactly one shared
and one unused name on each side.

### Recovery of every point list

For each choice $C$, all intersections $G_j\cap G_h$ across
its split of $J$ consist of the same single name. In fact
this name $L$ is independent of $C$. Fix any allowed rank.
Any two pairs with a common endpoint can be separated by
the same split, putting the common endpoint on one side
and both others on the other side. Both part sizes are
at least two. Such pairs connect all pairs. Similarly all
$H_i\cap H_l$ have the same singleton value $R$, using the
unique unused loss. Therefore the lists
$$
                    G_j\setminus\{L\},\qquad H_i\setminus\{R\}
$$
are disjoint of size $s$.

The gains at $CK$ contain every $G_j$ for $j\in C$ by (2),
already $sp+1$ names. The losses avoid every $H_i$ for
$i\in C$, excluding exactly $s(q-p)+1$ of the $sq+2$
possible losses. They therefore consist of **all** other
names on this side. These formulas give the membership
indicators on both new lists and fixed readings everywhere
else.

The allowed choices are closed under complementation in
$I\cup J$. Each rank is connected by exchanges inside the
two halves, and consecutive ranks are joined by exchanges.
We have reached precisely the impossible configuration in
[propagation](#propagation-along-a-connected-set-of-choices),
with first block $I\cup J$ and exterior distance $r$.
This proves (1).
