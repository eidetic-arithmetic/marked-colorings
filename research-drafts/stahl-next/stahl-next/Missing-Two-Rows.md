# Counting absent names rules out one direction of shortage

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The two blocks](Alternating-Shortages.md#two-blocks)

## Result

Take **any** complementary monotone extension in
the [actual marked setting](Opposite-Slices.md#two-distances)
and suppose $q+r=n$. Consider any shortest three-unit
interval, written $xK,xV$ with $|x|=q$ and
$K,V$ disjoint $r$-sets. Write $-x$ for the rest
of the ground set. The first and reverse arrays
can be read as first steps at $xK,-xK$, using
complementation.

* If $xK,-xK$ have offset one, **all common
  row lists are full**.
* If $xK,-xK$ have offset zero, **all common
  column lists are full**.

These are the only possibilities by the
[two-block equations](Alternating-Shortages.md#two-blocks).
No central band or matching assumption is needed.
In particular this gives a direct proof of the
[center row theorem](Center-Row-Shortages.md#result)
and [singleton column theorem](Singleton-Column-Shortages.md#result)
at the corresponding offsets, without minimality
of the sum of exchange distances.

## The proof

Suppose the offsets are one and there are $d>0$
short rows. All columns are full. The two starts
have Hamming distance $2sq$ and each has $sn+2$
names, so $sr+2$ names occur on both and $sr+1$
are absent at both. Write $A$ for the latter set.

The common loss lists cover $sr-d$ of the $sr+2$
present names. On a short row each side has two
further losses, all four distinct and outside these
common lists by off-row disjointness. Thus $d\ge2$.

Choose two short rows and different columns, giving
$T=K-u+v$ and $T'=K-u'+v'$. On going to $T$,
both starts gain the same $s$ names of $A$ since
the column is full. Therefore on $A$ the values
agree at $xT,-xT$. These endpoints form a shortest
four-unit interval by the [array formula](Alternating-Shortages.md#two-blocks).
For any internal neighbor $y=x-i+j$, the first
steps to $yT,-yT$ cannot change any name of $A$.
The offsets there are one, since the endpoints
at $T$ have offset zero. The same holds for $T'$.

Thus $yT,-yT'$ both have $sn+2$ names and their
union misses at least
$$
                      |A|-2s=s(r-2)+1 .
$$
Their Hamming distance is at most
$$
          2\big(2sn+3-s(r-2)-1-(sn+2)\big)
                         =2s(q+2).
$$
Their Johnson distance is $q+2$. Complementing
one endpoint gives excess at least three at
distance $r-2$, a contradiction.

For offsets zero interchange $K,V$ and complement
both starts. This interchanges rows and columns
and gives the second assertion.
