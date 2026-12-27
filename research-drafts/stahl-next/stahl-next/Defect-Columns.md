# A repeated arrival is necessary

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[First correction](Corrected-Absence.md#the-obstruction) ·
[Offset test](Defect-Fans.md#the-offsets) ·
[Component tree](Local-Deficit.md#the-component-tree)

## Result

Suppose $W+3$ names suffice for demands $1+e(C)$ on $KG(2n,n-1)$
with nonnegative integral weights of sum $W$. Add stars to equalize
the weights to $s$. Take any complementary monotone extension $P$
and suppose that its Hamming distances on the middle layer satisfy
$$
               D(X,Y)\ge 2s d(X,Y)-1\qquad (d(X,Y)\le2).         \tag{1}
$$

**At some high vertex two defects add the same point.**
Dually at some low vertex two defects remove the same point.
In particular the defect graph cannot be a matching.

We eliminate the second alternative as an escape from the
[corrected absence calculation](Corrected-Absence.md#the-obstruction).
The key is to keep the **direction** of every overlap. High
vertices can acquire new names from neighboring high vertices,
but under the contrary hypothesis the choices that do so all
lead to the same class of vertices. This will recover a fixed
missing name on each high component.

Use the [central offsets](Defect-Fans.md#the-offsets). High
and low have $sn+2$ and $sn+1$ names. A defect has length
$2s-1$ and joins opposite types. All other edges joining
opposite types have length $2s+1$, and equal types give
length $2s$. Assume no two defects at a high vertex have
the same arrival. By complementation no two at a low vertex
have the same departure. Two disjoint exchanges at any vertex
cannot both be defects by (1). Thus at any high vertex all
its defects use a single departure, if there are any.

## The direction of an overlap

At high $X$ write $X_a^j=X-a+j$. Call a row $a\in X$ regular
when none of the steps from $X$ removing $a$ is a defect.
All but at most one row are regular and $n\ge7$ by
[strict localization](Strict-Half.md). Each gain list
$G_j=P(X+j)\setminus P(X)$ has size $s$ and is used in full
on every nondefective step adding $j$.

Recall [the overlap calculation](Corrected-Absence.md#how-a-repeated-gain-pays-for-a-name).
If $G_j$ and $G_k$ intersect they meet in one name and, in
one order of the columns, every regular row $a$ has
$$
          X_a^j\ \text{high},\qquad X_a^k\ \text{low},
                    \qquad X_a^j X_a^k\ \text{a defect}.
$$
Call this an overlap directed from $j$ to $k$. The same
orientation holds if the two steps in the row are nondefective
even though the row is irregular. Indeed two low entries would
have identical losses and gains meeting in one name, and high
entries in different rows of the two columns violate (1).

Conversely if $X_a^j,X_a^k$ are high and low with a defect
between them, the steps from $X$ to both are nondefective.
The low entry cannot have two defects removing $k$.
The losses differ by one name by the
[common departure capacity](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
Hence the gains meet in one name, giving the overlap from
$j$ to $k$.

At most one column can point to any given $k$ since two
would give two defects at the same low entry removing $k$.
A column cannot point to another and itself be pointed to,
by its type in the regular rows.

## Only one column can point to others

Suppose we have overlaps from $j$ to $k$ and from $l$ to $t$
with $j\ne l$. The four columns are distinct, and every gain
list of the first pair is disjoint from every gain list of
the second. Take two regular rows $a,b$.

For $u=a,b$, at $X_u^j$ the gain lists on $l,t$ are **still $G_l,G_t$**.
Indeed the steps to $X_u^l,X_u^t$ are nondefective. All
defects at $X_u^j$ remove $j$, and the step to $X_u^t$
cannot be defective since the latter already has a defect
removing $t$. Both new gains contain the indicated $s$ names,
proving the assertion. Likewise at $X_u^l$ the lists on $j,k$
are unchanged.

Write $V_{vw}=X-a-b+v+w$. The step from $X_a^j$ removing
$b$ is in a regular row there, since its defects remove $j$.
Thus $V_{jl},V_{jt}$ are joined by a defect by the preserved
overlap. Similarly $V_{jl},V_{kl}$ are joined by a defect.
These are disjoint exchanges at $V_{jl}$, already impossible
by (1). This proves the assertion.

## At most one irregular high extension

For a fixed $(n-1)$-set $A$, at most one high extension
$A+i$ has its row $i$ irregular. Suppose instead that
$X=A+i,T=A+j$ both do. Take low $A+k,A+l$ joined by
defects to $X,T$ respectively. We have $k\ne l$ by the
restriction at low vertices. The converse in the overlap
calculation gives an overlap from $j$ to $l$ at $X$ and
one from $i$ to $k$ at $T$. For $a\in A$ the shared vertex
$A-a+i+j$ is high, with defects to $A-a+i+l$ and
$A-a+j+k$ by regularity. Again the two exchanges are
disjoint, impossible.

## Following the high vertices

Direct a high-high edge $X\to T$ whenever the row removing
$X\setminus T$ at $X$ is regular. Every such edge has at
least one direction by the preceding section. Put
$$
                    U(X)=\bigcup_{t\notin X}P(X+t).
$$
For an arrow $X\to T$ we have $U(X)\subseteq U(T)$.
Indeed write $X=A+i,T=A+j$. For $t\notin X$ regularity
gives
$$
                    P(X+t)=P(X)\cup P(A+t).
$$
This follows from full use of the gain list. Both palettes
on the right occur inside $U(T)$ by inclusion.

Within one high component identify vertices connected by
edges carrying both directions. Each resulting class has a
constant $U$. We claim that **all arrows leaving a class go
to the same class** if there are any.

* From $X$, an arrow to $X_a^j$ has no reverse precisely
  when the target has a defect removing $j$, hence to
  $X_a^k$ for some $k$. This gives an overlap from $j$ to
  $k$ at $X$. Conversely such an overlap gives these
  one-way arrows for every regular $a$. Only one $j$ is
  possible by the two-row argument.
* The targets $X_a^j$ over the regular rows belong to one
  class. In fact the edges between them carry both
  directions, since at each target the only irregular
  row removes $j$.
* If $X$ and $T$ are joined in both directions, they are
  regular on their common lower set $A$. Whenever $X$
  has any one-way arrow, it has one in this very row,
  to the irregular high extension of $A$. The same arrow
  from $T$ goes to that vertex. This proves the claim
  by following the edges carrying both directions.

In a finite connected graph with these arrows each class
therefore leads to a common terminal class or directed cycle.
Indeed the two ends of any arrow have the same eventual
destination. The sets $U$ are nondecreasing along arrows,
so there is a single terminal value containing all the
sets $U$ of the high component.

This value has at most $sn+2+ns$ names, leaving at least
one of the $2sn+3$ absent on the closed neighborhood of
the entire component. Complementation puts the same name
throughout the closed neighborhood of the complementary
low component. The [component tree](Local-Deficit.md#the-component-tree)
has two adjacent complementary components, a contradiction.
This proves the result.
