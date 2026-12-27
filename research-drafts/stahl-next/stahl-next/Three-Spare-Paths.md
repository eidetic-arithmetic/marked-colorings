# Three unexchanged pairs on the middle layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Nine parallel paths

On $2m$ points put $k=m-1$, with $m\ge4$. Suppose $W+2d+1$ names suffice for
demand $e(S)+d$ on the $k$-sets, where $e_i$ are nonnegative integers
of sum $W$ and $1\le d\le k$. Use
[complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path),
and put
$$
                h(X)=|P(X)|-e(X)-d+1\qquad (|X|=m).
$$
Call $h\ge2$ large and $h\le1$ small. These are opposite at complements
since $h(X)+h(X^c)=3$.

Suppose there is a monochromatic Johnson geodesic of length $p=m-3$.
Complement it if necessary to take the large color. Write it as
$$
              X_t=R\cup U_t,\qquad 0\le t\le p,
$$
where $R$ consists of the three common points, $B$ of the three unused
points, and $U_0,U_p$ partition the remaining set $M$ of $2p$ points.
Then:

* $d=1$.
* For **every** $i\in R$, $j\in B$ the path $U_t\cup(R-i+j)$ starts
  and ends small and changes color at least twice.
* For **every** $i\in R$, $j\in B$ the path $U_t\cup(B-j+i)$ starts
  and ends large and changes color at least **four times**.

In particular the last condition requires $p\ge4$. The bounds below
also depend on how the names are repeated at the two ends.

## Paths with three changes

If $X,Y$ exchange $i,j$, the intersection of their palettes contains
at least $e(X\cap Y)+d$ names. Their union contains at most
$e(X\cup Y)+d+1$ by taking complements. Thus
$$
 |P(X)\mathbin{\triangle}P(Y)|
 \le e_i+e_j+1-|h(X)+h(Y)-3|.                                  \tag{1}
$$
The last two terms together are at most one for a color change and
at most zero for equal colors. On a shortest path to a complement,
the total Hamming length is at least $W+2d+1$. Hence the path has
at least $2d+1$ changes. If there are just three then $d=1$, every
step attains the applicable bound $e_i+e_j$ or $e_i+e_j+1$, and
each name changes membership exactly once. A same-color step then
has both $h$ equal to 2 or both equal to 1, and on a change they
sum to 3.

After the given large path, exchange the three points of $R$ with
those of $B$ in any order. This is a shortest path to a complement,
so all three exchanges must change color. One can also use the
original path in reverse and then make these three exchanges. Thus
at either $t=0,p$ all palettes
$$
               P(U_t\cup S),\quad S\in\binom{R\cup B}3,
$$
have alternating colors according to $|S\cap B|$. Since $p\ge1$, $h(X_t)=2$ throughout, and $h=2,1$ on
the alternating large and small sets.

## The two endpoint palettes

Let $C$ consist of the names common to $P(X_0)$ and $P(X_p)$,
and $D$ of the names absent from both. Each exchange $u\to v$
along the large path drops $e_u$ names and adds $e_v$ names,
by equality and the palette sizes. Since no name changes twice,
$$
             |C|=e(R)+2,\qquad |D|=e(B)+1.
$$
Write $A_t=P(X_t)\setminus C$. It consists of $e(U_t)$ names,
each in exactly one of $A_0,A_p$. These names stay fixed during
the three last exchanges in either completion.

For $t=0,p$ denote the single and double exchange palettes by
$$
 F_{ij}^t=P(U_t\cup(R-i+j)),\qquad
 G_{ij}^t=P(U_t\cup(B-j+i)).
$$
There are sets $L_i^t\subset C$ and $H_j^t\subset D$ such that
$$
  F_{ij}^t=A_t\cup(C\setminus L_i^t)\cup H_j^t,\qquad
           |L_i^t|=e_i+1,\quad |H_j^t|=e_j.                    \tag{2}
$$
Indeed a change attains both the lower bound on intersection and
the upper bound on union. Its intersection is exactly $P(X_t-i)$
and its union exactly $P(X_t+j)$. This gives the separate dependence
on $i$ and $j$. By complementation
$$
          G_{ij}^t=A_t\cup L_i^{p-t}\cup(D\setminus H_j^{p-t}).
                                                                    \tag{3}
$$
For $i\ne i'$ and $j\ne j'$ one may take $F_{ij}^t,G_{i'j'}^t$
as the two intermediate palettes of a completion. No membership
can change twice, giving
$$
         L_i^0\cap L_{i'}^p=\varnothing,\qquad
         H_j^0\cap H_{j'}^p=\varnothing.                       \tag{4}
$$
At either end, each pair of distinct $L$-sets intersects. Both
avoid the third $L$-set at the other end, and their three sizes
sum to $|C|+1$. Thus
$$
         a_i=|L_i^0\setminus L_i^p|\ge1,\qquad
         b_j=|H_j^0\setminus H_j^p|\ge0.
$$
The distance between the two ends in (2) or (3) equals
$e(M)+2(a_i+b_j)$. By (1), each corresponding path changes color
at least $2(a_i+b_j)$ times.

## Two changes cannot suffice for a double exchange

Fix $i,j$ and suppose the path with palettes
$G_t=P(U_t\cup(B-j+i))$ has just two changes. Then $a_i=1$ and
$b_j=0$. Its Hamming length equals the distance of its ends, so
each name present at both ends stays present throughout. Take $t$
with $G_t$ small.

Start at $X_0$, follow the large path to $X_t$, exchange two
points to reach $U_t\cup(B-j+i)$, follow the double exchange
path to its end at $p$, and finally exchange $i$ for $j$.
This is a shortest path to a complement. It changes color exactly
three times, once during the two exchanges at $t$, once on the
suffix and once on the final exchange. The same is true starting
at $X_p$ and going toward 0. Thus each name changes membership
just once on either route. This forces the following disjoint
sets of names into $G_t$:

* $L_i^0\cup L_i^p$, of size $e_i+2$. These names are in $C$
  and present at one or both ends of the double exchange path.
  Use the route going to an end where the name is present.
* $D\setminus H_j^0$, of size $e(B-j)+1$. They are present at
  both ends of that path since $H_j^0=H_j^p$.
* $A_t$, of size $e(U_t)$. Each of these names is absent at one
  of $X_0,X_p$. On the route from that end it has already entered
  by $X_t$.

This gives $h(U_t\cup(B-j+i))\ge3$, contradicting smallness.
The color changes occur in even number, proving the bound.
