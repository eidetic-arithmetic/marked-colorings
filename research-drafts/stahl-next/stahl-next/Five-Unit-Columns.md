# Moving a short gain column at excess five

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[First five units](First-Five-Units.md#result) ·
[The minimizing extension](Single-Restoration.md#minimizing-the-sum-of-distances)

## Result

Suppose in the [actual marked setting](Opposite-Slices.md#two-distances)
the first distance with excess at least five in a minimizing
extension is $t=n-2$. Call a pair at distance two with excess
$-2$ a deficient pair. By the
[endpoint calculation](First-Five-Units.md#a-zero-on-the-exterior)
the two offsets agree and are zero or one. Complement both
starts if needed to make them one. Write the pair as
$$
                 X=Iab,\qquad Z=Icd,\qquad
                 J=(Iabcd)^c .
$$
Thus $|I|=|J|=t$. A common row or column is short if the two
loss or gain lists on the internal steps $i\to j$ have fewer
than $s$ names in common. All shortages equal one, and rows
and columns cannot both be short.

**If there is a short column, one exchange at one of the
starts gives another deficient pair at offset one with no
short rows or columns.** At that new start the name lost
on every internal step belongs to both immediate subsets
obtained by deleting one of the two points outside $I$.

We use repeatedly that every pair at distance at least
three has excess at least $-1$, by complementation and the
hypothesis on $t$. Indeed $q\ge r+1\ge4$ by the
[two thresholds](Opposite-Slices.md#two-distances), so
$m=2<q$ in the endpoint calculation and $n=t+2\ge7$.

## At a short column

Write $C=P(X)\cap P(Z)$, $U=P(X)\setminus C$,
$V=P(Z)\setminus C$. Then
$$
                  |C|=st+3,\qquad |U|=|V|=2s-1 .
$$
Since a column is short, every row is full. The losses at
$X,Z$ on removing $i\in I$ are $A_i+L,A_i+R$ respectively,
with the $A_i$ disjoint of size $s$ and $L,R$ distinct
outside them in $C$. This follows as in
[first five units](First-Five-Units.md#saturation-one-level-below-the-two-starts)
by comparing two departures at a fixed arrival.

Call $a$ protected if $L\in P(I+a)$, and likewise for $b$.
At least one is protected. Otherwise all immediate subsets
of $X$ omit $L$, yet at least $t^2>n^2/2$ steps lose it.
[Changing it and its opposite](Single-Restoration.md#minimizing-the-sum-of-distances)
would improve the objective. The same holds on the other
side with $R$. Take $a,c$ protected.

Fix a short $j\in J$. Its gain lists at the two starts are
$B+g,B+f$, with $|B|=s-1$ and $g\ne f$, all outside
$C,U,V$. Put
$$
                  W=C\cup B,\quad T=Iaj,\quad S=Icj .
$$
Use $+$ and $-$ for adjoining and deleting sets or single
names. By saturation of $X+j,Z+j$ on the internal steps,
$$
             P(T)=(W-M)+U',\qquad P(S)=(W-N)+V',
$$
where $U'\subseteq U+g$, $V'\subseteq V+f$.
Here $M,N\subseteq W$ with $|M\cup N|\le1$, since the
two palettes contain $P(I+j)$ of size at least
$s(t+1)+1=|W|-1$. Also $L\notin M$, $R\notin N$.

Put $X_i=X-i+j$, $Z_i=Z-i+j$. Thus
$$
       P(X_i)=(W-A_i-L)+U+g,\qquad
       P(Z_i)=(W-A_i-R)+V+f .
$$
Both are low. Choose $i$ with $A_i$ avoiding $M,N$.
On moving from $X_i$ to $T$ the loss capacity gives
$2s-|U'|+|M|\le s$. Similarly $|V'|\ge s+|N|$.
But $P(Iacj)$ contains both $P(T),P(S)$, so
$$
      s(t+3)+2\ge |W|-|M\cap N|+|U'|+|V'|
                   \ge s(t+3)+2+|M\cup N| .
$$
Consequently
$$
                M=N=\varnothing,\qquad |U'|=|V'|=s .
$$
Both $T,S$ are high, and $T,Z$ and $X,S$ are deficient
pairs since their common palette is still $C$.

## The extra gain cannot be dropped

Every step $T\to X_i$ loses $A_i+L$ and gains
$(U+g)\setminus U'$. Thus $T$ has exactly the original
loss lists on all internal departures in the new pair
$T,Z$, including when the arrival is different from $b$.
This uses fullness for the new pair. Similarly the loss
lists at $S$ have not changed. In particular all common
rows on both new pairs are still full.

We claim $g\in U'$ and $f\in V'$. Otherwise, say
$g\notin U'$, the adjacent $X,T$ have distance $2s-2$
in their palettes. Make one internal exchange at each
with distinct departures and distinct arrivals in $J-j$.
The two steps each have length $2s+1$ and both lose $L$.
The final vertices are at distance three, yet their
palette distance is at most
$$
                      (2s-2)+2(2s+1)-2=6s-2 ,
$$
a contradiction.

## Two protected points forbid a short column

Suppose both $a,b$ are protected. Then the same conclusions
apply with $b$ instead of $a$. Consider
$$
                   M_i^{ac}=I-i+a+c+j
$$
and the three alternatives replacing $a$ by $b$ or $c$ by
$d$ or both. They are the middle vertices on shortest
paths between $X_i,Z_i$. These low vertices have excess
two at distance two. Thus all eight steps to the middle
are full and change only distinguishing names.

The common part of $P(X_i),P(Z_i)$ is
$W-A_i-L-R$. Outside it they have respectively $U+g+R$
and $V+f+L$, each of size $2s+1$. At $M_i^{ac}$ the
remaining sets of names are therefore
$$
          Q_a^i\subseteq U+g+R,\qquad H_c^i\subseteq V+f+L,
          \qquad |Q_a^i|=|H_c^i|=s+1.
$$
The first is the gain at $Z_i$ on adding $a$, hence
unchanged when $c$ is replaced by $d$. The second is
the gain at $X_i$ on adding $c$ and independent of the
choice between $a,b$.

By the full step $T\to X_i$ we have
$$
          P(T-i)=(W-A_i-L)+U'\ \subseteq\ P(M_i^{ac}).
$$
In particular $Q_a^i$ contains **both** $R$ and $g$,
and $Q_b^h$ contains both as well for any $h$. Take
$h\ne i$. The vertices $M_i^{ac},M_h^{bd}$ have distance
three. The two common parts contribute $2s$ differences.
The $Q$ sets contribute at most $2s-2$, and the $H$
sets at most $2s$ since they are two $(s+1)$-sets in
$2s+1$ names. Again we get at most $6s-2$, impossible.

Thus a short column is impossible when both points
are protected, on either side. Return to the original
short $j$. The palette $P(I+j)$ is in $W$ and omits at
most one of its names, so contains $L$ or $R$. In the
first case $T$ has both $a,j$ protected, in the second
$S$ has both $c,j$ protected. The corresponding new
deficient pair has full rows and now also full columns,
as claimed.
