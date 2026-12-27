# Matching opposite sites a second time

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## At least three opposite bad incidences

Keep the [three-partner setting](Single-Repetition.md#at-least-two-incidences).
In particular $X,Y,K$ have sizes $3,5,3$, $C_a=X\cup(K-a)$
is aligned with $Y$ with tips $j,a$, and the bad incidences
are the pairs $(a,y)$ where $y\in Y$ is bad for $C_a,Y$.

**Below 90 misses at least three incidences are bad.**
The cases of zero and one are already proved in the link.
Suppose exactly two are bad. Each gives a distinct inactive
miss $Y-y+a$ by the [single-color reduction](Three-Partners.md#reduction-to-repetitions-of-a-single-color).
Write $q=1$ or 2 for the number of exceptional columns, those
participating in a bad incidence. Every column is good for at
least one $a$, and there are at least three ordinary columns.

## The cost at ordinary columns

Use the [same cells and tests](Single-Repetition.md#counting-the-tests-at-the-exchanged-sites).
We retain all triples as tests this time. At each ordinary cell
$(x,t)$ write $F=Y-t+x$. Use three kinds of cells.

* At $u$ cells all four exchanged sites are missed and
  inactive.
* At $d$ cells $F$ is colored, so all three sites from
  $C_a$ are missed.
* At $c$ cells $F$ is missed and active, and the three sites
  from $C_a$ are colored.

These exhaust the possibilities by agreement of selection, so
$u+d+c=3(5-q)$. At exceptional cells use just the choices of
$a$ with the column good. They give at least one miss per cell.
When $q=2$ let $r$ count rows $x$ in which both exceptional
cells are unselected, taking $r=0$ when $q=1$. These give at
least four additional misses per such row, since each unselected
exceptional cell then has at least three misses. Including the
four bases and the two sites $Y-y+a$ above gives at least
$$
                           21+3u+2d+4r.                        \tag{1}
$$

For a pair $p\subset Y$ and $h\in K\cup\{j\}$ put
$W(x,p,h)=(Y\setminus p)+x+h$. A test $(x,p,a)$ passes
when $W(x,p,j),W(x,p,a)$ are colored 2 and 3 respectively.
First consider pairs $p$ with an ordinary point $t$.
Put $p=\{t,w\}$.

* If $(x,t)$ is unselected, every failure requires $W(x,p,a)$
  missed. Indeed $F$ has all three partners from the cell,
  so a bad point $w$ in $F$ must repeat 3 by
  [the different-color exclusion](Triple-Witnesses.md#when-the-second-side-has-a-different-repetition).
  This applies whether or not $w$ was good in $Y$. For each
  $a$ there are at most two bad points in $F$, giving at most
  six failures charged to this cell.
* If $(x,t)$ is selected, any failure requires $(a,w)$ to be
  a bad incidence in $Y$, by [persistence on the good points](Twin-Witnesses.md#one-and-two-exchanges).
  Hence there are at most two failures charged here. The
  witness $W(x,p,j)$ has color 2 since $w$ is good for some
  choice of $a$. At a cell counted in $c$, $F$ is active
  with extension color 3 on every $a\in K$, so any failure
  again requires $W(x,p,a)$ missed.

Assign each failure to one ordinary point of the pair, even
when both are ordinary. Thus among these tests at most
$h_0\le6u+2c$ failures are charged to cells of types $u,c$,
and $h_1\le2d$ are charged to type $d$, where $h_0,h_1$
denote the actual counts. The first group supplies $h_0$
distinct missed sites $W$.

## The second matching

Use the [two layers](Single-Repetition.md#paying-for-the-two-omitted-choices)
and an additional family
$$
 \begin{aligned}
 L(x,p,a)&=(X-x)\cup p\cup\{a\},\\
 R(x,p,a)&=\{x\}\cup p\cup(K-a),\\
 T(x,p)&=(X-x)\cup(Y\setminus p).
 \end{aligned}
$$
The three lists are separate from one another and from all
previously counted sites, by the counts on $X,Y,K$ and the
presence of $j$.

Every $L$ is restricted to color 1 if a test $(x,p,b)$ passes
for some $b\ne a$. As before a disjoint witness of color 2
is obtained from an ordinary $t\notin p$. Explicitly, for
any ordinary $t$ the two sites
$$
          \{x,t\}\cup(K-a)\cup\{j\},\qquad \{x,t\}\cup K
$$
have colors 2 and 3. Exchange one point of $X-x$ for $t$ in
$C_a$ and replace the other by $j,a$, respectively. This
uses persistence or the three good ordinary positions at an
unselected cell. Thus $T(x,p)$ is also restricted to color
1 when $p$ **contains** an ordinary $t$. Each $R$ is
restricted to 1 whenever $(z,p,a)$ passes for some $z\ne x$.

Write $e_L,e_R$ for the numbers without these restrictions
in the two main layers. On pairs $p$ containing an ordinary
point the contributions to **each** count are at most
$h_0+h_1$. Indeed $l$ failing tests at fixed $x,p$ leave
at most $\binom l2\le l$ sites $L$ unrestricted, and the
same holds for $R$ at fixed $p,a$.

If $q=2$ write $p_*$ for the one remaining pair. Some
$a_*$ has both columns good, so its test passes whenever
at least one of the cells on row $x$ at these columns is
selected. Consequently on $p_*$ at most $3+2r$ sites $L$
are unrestricted, at most one per row outside the $r$
exceptions. The number $e_R^*$ unrestricted there is at most
$6+r$, since for $a_*$ it is at most $\binom r2\le r$.
Take $e_R^*=0$ if $q=1$.

Match $L$ to $R$ as before by disjoint column pairs at fixed
$x,a$. Retain only the matched pairs with both sites restricted
to 1. Among the $90-e_R$ restricted sites $R$, say $l$
lose their partner, so $l\le e_L$. Each such site is disjoint
from $T(x,p)$ with its own indices. Outside $p_*$ use this
second matching, taking one site per distinct $T$. Each $T$
can be needed at most three times. We have proved that these
layers give at least
$$
              90-e_R-\tfrac23 e_L-\tfrac13 v
$$
misses, where $v=0$ for $q=1$ and $v=9-e_R^*$ for $q=2$.
Indeed the first matching gives $90-e_R-l$ and the second
gives at least $(l-v)/3$ without reuse.

## The totals

On pairs with an ordinary point the losses in this estimate
are at most $5(h_0+h_1)/3$. For $q=2$ the extra loss on $p_*$
is at most
$$
               e_R^*+\tfrac23(3+2r)+\tfrac13(9-e_R^*)
                            \le9+2r .
$$
Combining with (1) and the $h_0$ distinct missed sites gives
at least
$$
 \begin{aligned}
     &111+3u+2d+4r-\tfrac23 h_0-\tfrac53 h_1-[q=2]\,(9+2r)\\
     &\hspace{12mm}\ge111-u-\tfrac43(c+d)+2r-9[q=2].
 \end{aligned}
$$
This is at least 95 for one exceptional column and 90 for two.
