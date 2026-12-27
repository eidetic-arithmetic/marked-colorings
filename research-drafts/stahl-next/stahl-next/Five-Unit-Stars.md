# Keeping the same core across all arrivals at excess five

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full lists](All-Five-Lists.md#result) ·
[The two moves](Five-Unit-Columns.md#at-a-short-column)

## A star of deficient pairs

Let the first distance of excess five be $t=n-2$ in a
minimizing extension. Take **any** high pair at distance
two with excess $-2$. After interchanging sides and
renaming the two points on a side, write the pair as
$X_b=Iab$, $Z=Icd$ with common core $I$. Write
$D$ for the $t+1$ points outside $Iacd$.

For **every** $p\in D$, the vertex $X_p=Iap$ forms such
a pair with $Z$. There are disjoint sets of names
$C,U_*,V,B_p$ for $p\in D$, of respective sizes
$st+3,s-1,2s-1,s$, with
$$
             P(X_p)=C+U_*+B_p,\qquad P(Z)=C+V .            \tag{1}
$$
All these pairs have the same loss lists $A_i+L,A_i+R$
on departure $i\in I$. On every arrival $q\in D-p$ both
starts have gain list $B_q$.

In particular one point carries a packet of just $s-1$
names on this whole family. Although the original pair
has many possible neighbors, the proof needs to change
just one point at a time, without moving $I$.

## The possibilities for an extension

Begin with $X=Iab,Z=Icd,J=(Iabcd)^c$ and the
[full lists](All-Five-Lists.md#result). Use disjoint parts
$P(X)=C+U$, $P(Z)=C+V$, with $|U|=|V|=2s-1$.
For $j\in J$ call the common gain list $B_j$.

Choose $a,c$ protected, so $L\in P(I+a)$ and
$R\in P(I+c)$ by [minimization](Five-Unit-Columns.md#at-a-short-column).
Set $T_a(j)=Iaj,\ S_c(j)=Icj$. We allow also $b$ in
place of $a$ at any $j$ for which $L\in P(Ibj)$, and
similarly on the other side. With $W=C+B_j$ write
$$
       P(T_a(j))=(W-M)+U',\qquad
       P(S_c(j))=(W-N)+V'
$$
where $U'\subseteq U$, $V'\subseteq V$, since these
vertices lie under $X+j,Z+j$ respectively. Put
$x=z(T_a(j))-1,\ y=z(S_c(j))-1$. Both are nonnegative
by the [protected point calculation](All-Five-Lists.md#a-protected-point-gives-a-high-extension).
Counting the two palettes separately and then using the
capacity of $Iacj$ gives
$$
 \begin{aligned}
 |U'|&=s-1+|M|+x,\qquad |V'|=s-1+|N|+y,\\
 s(t+3)+2 &\ge |W|-|M\cap N|+|U'|+|V'|,\\
 |M\cup N|+x+y&\le1 .
 \end{aligned} \tag{2}
$$

No member of $B_j$ is missing. Otherwise, say on the first
side, $M$ consists just of that member, $x=0$ and $|U'|=s$.
Then $T_a(j),Z$ form a high deficient pair with the same
intersection $C$. At $T_a(j)$ the losses on removing $i$
and adding $b$ are $A_i+L$, by comparing with $X-i+j$.
Thus the new pair has unchanged losses.
But $X,T_a(j)$ would have palette distance $2s-2$.
Making different internal moves with distinct departures
and arrivals in $J-j$ loses $L$ on both sides and gives
distance at most $6s-2$ at three exchanges, as in the
[extra gain argument](Five-Unit-Columns.md#the-extra-gain-cannot-be-dropped).
This is impossible.

## Constancy at a protected point

At protected $a$ all choices $j$ work. Between any two
such choices $B_j$ is replaced by the entire new gain list.
Thus each palette has offset at most one by gain capacity,
so exactly one. No further change is possible, giving
$$
          P(Iaj)=(C-M_a)+U_a+B_j\qquad(j\in J)              \tag{3}
$$
with $|M_a|\le1$, $|U_a|=s-1+|M_a|$. The same holds at $c$
with sets $N_c,V_c$. If $M_a$ is empty we already have
(1), with $U_*=U_a$ and $B_b=U-U_a$. Indeed $Iaj,Z$ are
deficient and losses are unchanged on removing $i$, by the
same comparison with $X-i+j$ as before. This comparison
also gives gain $B_b$ on adding $b$, and all other gains
are common with $Z$. The case $N_c=\varnothing$ is symmetric.

It remains to assume
$$
                        M_a=N_c=\{m\}
$$
by (2). Here $m\in C-\{L,R\}$. For every $j$ the palette
at $I+j$ lies in $(C-m)+B_j$, and its demand omits at most
one name of this set. Thus it contains $L$ or $R$.

## The other choice at an arrival

If $L\in P(I+j)$ consider $Ibj$. By (2) against $Icj$
it is high, with possible omission only $m$, and we
know it contains $B_j$. Thus $Ibj$ and $Iak$ for $k\ne j$
each delete $s$ names from $P(X)$, gaining $B_j,B_k$
respectively. The two deletions are disjoint. Otherwise
the palette distance would be at most $4s-2$, contrary to
the [common loss restriction](All-Five-Lists.md#a-protected-point-gives-a-high-extension)
with $L$. In particular $Ibj$ does not omit $m$, and its
$s$ deletions must be precisely $U_a$, since the $Iak$
deletions are $(U-U_a)+m$ and $|U_a|=s$. Hence
$$
                  P(Ibj)=C+(U-U_a)+B_j .                   \tag{4}
$$
So $Ibj,Z$ form another deficient pair. On adding $a$ and
removing $i$ from $Ibj$ we reach $X-i+j$. This gives the
old loss list $A_i+L$ and gain list $U_a$. Consequently
$Z$ has gain list $U_a$ on adding $a$ and removing any
$i\in I$, by fullness. Likewise if $R\in P(I+l)$ for
some $l$ then $X$ has gain list $V_c$ on $c$.

## Both kinds of arrival would underfill one facet

Suppose both conclusions apply, possibly at the same $j=l$.
On the pair $Ibj,Z$, the protected point $c$ still works at
$Z$. Apply (3) there, with arrival set $(J-j)+a$. Every
$k\in J-j$ keeps its original gain list at $Z$ since the
step from $Z$ is the same. Thus the constant part of (3)
at $c$ is still $(C-m)+V_c$, giving
$$
                     P(Iac)=(C-m)+U_a+V_c .
$$
Choose $i$ with $m\notin A_i$. The lower facet $I-i+a+c$
is contained in $Iac$, $X-i+c$ and $Z-i+a$. From the latter
two the available palettes are respectively
$$
            (C-A_i-L)+U+V_c,\qquad (C-A_i-R)+V+U_a .
$$
Intersecting all three leaves
$$
                        (C-A_i-L-R-m)+U_a+V_c ,
$$
of size $s(t+1)$, one short of demand.

Thus, after interchanging sides if necessary, $L\in P(I+j)$
for **every** $j\in J$. Now (4) gives (1) with $a,b$ exchanged,
$U_*=U-U_a$ and the new list on $a$ equal to $U_a$.
All claims about losses and gains were checked at (4).
