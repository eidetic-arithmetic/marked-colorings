# No short loss row at the last possible five-unit distance

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Deficient pairs](Five-Unit-Columns.md#result) ·
[First five units](First-Five-Units.md#result)

## Result

Suppose $t=n-2$ in a minimizing extension, where $t$ is
the first distance attaining excess five. Take **any** pair
of high vertices
$$
                X=Iab,\qquad Z=Icd,\qquad J=(Iabcd)^c
$$
with excess $-2$. Then **all common loss rows have size
$s$**. Consequently, by [moving a column](Five-Unit-Columns.md#result),
some such pair has all rows and columns full.

We use the [endpoint rules](First-Five-Units.md#a-zero-on-the-exterior).
Both $I,J$ have size $t$, with $n\ge7$ by
[the threshold bounds](Five-Unit-Columns.md#result).
Every pair at distance at least three has excess at least
$-1$. Write $P(X)=C+U$, $P(Z)=C+V$, with disjoint parts
of sizes $st+3,2s-1,2s-1$ respectively.

Suppose there is a short row. All columns then have full
common gain lists $B_j$ of size $s$, mutually disjoint and
outside $C+U+V$. The losses at $X,Z$ on row $i$ are
$A_i+L_i,A_i+R_i$ in $C$. The common lists $A_i$ are
mutually disjoint, outside all $L_h,R_h$. The union of the
$L_h$ and the union of the $R_h$ are disjoint. Within one
family repetitions are allowed. A full row has
$|A_i|=s$ and singleton $L_i,R_i$. A short row has
$|A_i|=s-1$ and two names in each of $L_i,R_i$.

## Comparing omissions on two rows

Fix a short row $i$ and write
$$
 C_i=C-(A_i+L_i+R_i),\qquad U_i=U+R_i,\qquad V_i=V+L_i .
$$
For any $j\in J$ the low vertices $X-i+j,Z-i+j$ have
common part $C_i+B_j$ and differences $U_i,V_i$, each
of size $2s+1$. Hence both steps along any two-step path
between them are full and use only the differences. At
the intermediate $M_{ij}^{ac}=I-i+a+c+j$ we have
$$
       P(M_{ij}^{ac})=C_i+B_j+Q_a+H_c,\qquad
       Q_a\subset U_i,\quad H_c\subset V_i,\quad
       |Q_a|=|H_c|=s+1 .                                  \tag{1}
$$
Here and below $a,c$ can be replaced independently by
$b,d$. The gain $Q_a$ at $Z-i+j$ depends on $a$ and
not $c$, and likewise for $H_c$. Neither depends on $j$
at fixed $i$, since changing $j$ already spends $2s$
on the $B$ lists and equal palette sizes give even distance.

The part in (1) outside $B_j$ is obtained by deleting
just $3s-1$ names from the **same set** $C+U+V$.
Indeed we omit $A_i$, $U_i-Q_a$, $V_i-H_c$. If $h$ were
another short row, take $l\ne j$ in $J$ and compare
$M_{ij}^{ac},M_{hl}^{bd}$. Their distance is four but the
palette distance is at most
$$
                          2s+2(3s-1)=8s-2 .
$$
This proves uniqueness of the short row.

## Four vertices without the arrival

For $l\ne j$, comparison of $M_{ij}^{ac},M_{il}^{bd}$
at distance three gives
$$
           2s+|Q_a\triangle Q_b|+|H_c\triangle H_d|\ge6s-1 .
$$
Both differences are even and at most $2s$, hence
both are $2s$. In particular $Q_a\cup Q_b=U_i$ and
$H_c\cup H_d=V_i$.

Define $N_c=I-i+a+b+c$ and $N_a=I-i+a+c+d$, likewise
$N_d,N_b$. The upper set $N_c+j$ contains the two middle
vertices $M_{ij}^{ac},M_{ij}^{bc}$. Their union of palettes
$C_i+B_j+U_i+H_c$ exhausts its capacity $s(n+1)+2$.
Intersect over $j$ and use $X-i\subset N_c$ to get
$$
     C_i+U_i\ \subseteq\ P(N_c)\ \subseteq\ C_i+U_i+H_c.
$$
The first set is exactly $P(X-i)$ by the original full step.
Similarly $C_i+V_i\subseteq P(N_a)\subseteq C_i+V_i+Q_a$.

Call a vertex complete here if it attains its upper inclusion.
For each choice of $a,c$ at least one of $N_a,N_c$ is
complete. Otherwise their palettes intersect in at most
$$
                    |C_i|+|Q_a|+|H_c|-2=s(n-1),
$$
too little for their common subset $I-i+a+c$. There cannot be an incomplete
vertex on each side. Consequently, after interchanging sides if necessary, **both $N_c,N_d$
are complete**.

## The repeated loss has nowhere to stay

The vertices $N_c,Z$ are high and differ by two exchanges.
Their common part $C_i+R_i+H_c$ has size $st+3$. Thus
they form a new deficient pair. Its common points are
$I-i+c$ and the unused points outside the two starts are
still $J$. On departure $c$ at $N_c$ the new vertex is
$X-i+j$, so the loss list is precisely $H_c$. The
corresponding loss list $E_c$ at $Z$ has $s+1$ names
with at least $s-1$ in $H_c$, by the endpoint rules.
The same holds for $d$.

At $Z$ all $n$ departures into $J$ are now full. Their
loss lists pairwise intersect, by comparing two departures
with a common arrival. In particular the full original rows
$h\in I-i$ have losses $A_h+R$ with one common $R$, also
in $R_i$. Since $H_c\subset V+L_i$ misses every $A_h$,
the two available places in $E_c$ outside $H_c$ cannot
meet all $t-1$ disjoint lists $A_h$. Thus $R\in E_c$
and likewise $R\in E_d$.

Every immediate subset of $Z$ therefore omits $R$, and
$R$ changes on at least $nt>n^2/2$ exchanges there.
The [complementary modification](Single-Restoration.md#minimizing-the-sum-of-distances)
contradicts minimality. This excludes the last short row.
