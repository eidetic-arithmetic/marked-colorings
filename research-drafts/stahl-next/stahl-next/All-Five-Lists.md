# Every shortest five-unit interval at the last distance has full lists

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Short rows](Five-Unit-Rows.md#result) · [Moving a column](Five-Unit-Columns.md#result)

## Result

At $t=n-2$ in a minimizing extension, **every common list
on every shortest five-unit interval is full**. Here $t$
is the first distance with excess at least five. Equivalently,
take [any high pair of excess $-2$](Five-Unit-Columns.md#result)
at distance two. On every exchange with departure common
to the two and arrival outside both, the gains agree and
the losses differ by replacing just one repeated name
by another.

Write $X=Iab,\ Z=Icd,\ J=(Iabcd)^c$ and
$$
                   P(X)=C+U,\qquad P(Z)=C+V
$$
for disjoint parts with $|C|=st+3$ and $|U|=|V|=2s-1$.
By the [row result](Five-Unit-Rows.md#result) the losses on
$i\to j$ at $X,Z$ are $A_i+L,A_i+R$ with the lists
$A_i$ disjoint of size $s$, $L\ne R$.

## A protected point gives a high extension

Suppose $k\in J$ has a common gain list $F_k$ of size
$s$. Take $a$ protected, meaning $L\in P(I+a)$, and put
$Y=Iak$. Then $Y$ has offset at least one, and $L$ is
absent at $Y-i$ for every $i\in I$. In fact the same
conclusions hold if we just know $L\in P(Y)$.

Indeed $P(I+k)\subseteq P(X+k)\cap P(Z+k)=C+F_k$.
By its demand it omits at most two of these names. Hence
$P(Y)$ contains all of $A_i$ for some $i$, since $t\ge5$.
The step from the low $X-i+k$ to $Y$ gains $A_i+L$ and
can lose at most $s$, proving the offset bound. For every
$i$, $Y-i$ lies below $X-i+k$, so omits $L$.

Consequently, if $Iuv$ and $Iwx$ have four different
points outside $I$, both have offset at least one and
both carry $L$ while losing it on every lower facet indexed
by $I$, then
$$
                         D(Iuv,Iwx)>4s-2 .
$$
Indeed excess less than $-2$ at distance two would contradict
[the first five units](First-Five-Units.md#a-zero-on-the-exterior)
by complementation. At equality both arrays must be saturated
on first steps and avoid overlap on different rows and
different columns. Yet both would lose $L$ on every step.

## The two moves at the same column

Suppose $j$ is short with gain lists $B+g,B+f$. Use the
[two moves](Five-Unit-Columns.md#at-a-short-column)
with protected $a,c$ and write
$$
                T=Iaj,\qquad S=Icj .
$$
Thus $T,Z$ and $X,S$ are high deficient pairs, and
$$
        P(T)=C+B+g+U_0,\qquad P(S)=C+B+f+V_0
$$
where $U_0\subset U$, $V_0\subset V$ have size $s-1$
by [retention of the extra gains](Five-Unit-Columns.md#the-extra-gain-cannot-be-dropped).
After interchanging sides if necessary, $L\in P(I+j)$.
Thus $T,Z$ has all lists full, with unchanged losses.

At $Z$ choose $k\in J-j$ with gain list $F_k$ avoiding
$f$. These lists are pairwise disjoint on the new pair,
so at most one choice is lost. They also avoid $C,U,V$
by the original pair, and $B+g$ by the new pair.
In particular $F_k$ misses $P(S)$.

Apply the preceding argument at $T,Z$ retaining $j$.
The vertex $Y=Ijk$ has offset at least one, contains $L$
and omits it on every lower facet indexed by $I$.
Since $Y$ lies below both $T+k$ and $S+k$,
$$
        P(Y)\setminus P(X)\subseteq B+g+F_k,\qquad
        |P(Y)\setminus P(S)|\le s .
$$
But all $s+1$ names of $g+F_k$ are absent at $S$.
Thus $Y$ has gained at most $2s-1$ names from $X$,
and lost at most as many by its offset. This contradicts
$D(X,Y)>4s-2$ above. No short column exists.
