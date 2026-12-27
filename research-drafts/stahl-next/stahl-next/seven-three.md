# A single Hilton–Milner center among seven marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass saving for $1+e(S)$ on $n\ge16$ points
with seven positive weights, let a unit $a$ center a maximal
Hilton–Milner class. Among the **five other marks in its
six-point block**, at most **two** units can center classes
whose exceptions all contain a common four-set.
The other weights are arbitrary.

Consequently a [minimum-mass first failure](heavy.md#theorem)
with a triple mark has **mass seven or eight**. Indeed
[the assignment test](triple-units.md#result) forces all other
marks to be units and mass at most nine. At nine
[moving centers](seven-centers.md#result) forces a single
unit Hilton–Milner center and at least four more units assigned
classes with four common points in their exceptions. At most
one of these can lie outside the block.

## Three kinds of four-sets

Take maximal classes. Write $B$ for the block of $a$,
$r$ for the seventh mark and $E_i=B-i$. By
[one-exception repair](repair.md#one-exception) the block
consists of positive points and the full palettes satisfy
$$
                     P(E_i)\subseteq P(E_a)=L
$$
with equality for each unit in $B$. Suppose three other units
$i$ in $B$ have classes $F_i$ as in the result, with respective
four-sets $Q_i$ off $i$. Put these three units together with
$a$ in $H$. Label the two points of $B$ outside $H$ by $1,2$
and call $r$ point $3$.

Each $F_i$ contains every site through $i$ meeting $Q_i$.
These classes and the one at $a$ are distinct, since the
full pairs through one center give sites off a different
center avoiding its prescribed four-set. There are two cases.

* If $F_i\in L$ it serves $E_i$, so $Q_i=B-i-z_i$ for
  some $z_i\in B-i$. Call this type A.
* Otherwise $Q_i$ misses $B$ altogether. Indeed the class
  misses $E_j$ for all other units $j$ in $B$, each such site
  containing $i$. Their union covers $B$. If $Q_i$ contains
  $r$ call it type B, and otherwise type C.

### A single triple for type B

We claim that all type B four-sets coincide. Write $Q=Q_i$.
Apply [ordered repair](repair.md#exceptions-through-a-common-trace)
at $i$ but [keep the surviving exceptions](repair.md#keeping-the-surviving-exceptions).
All survivors are $Q+j$ with $j\in B-i$. Moreover $Q+i$
misses $E_i$, so all processed colors lie outside $L$.
Thus the Hilton–Milner class at $a$ is unchanged and all
original memberships of $L$ at the $E_j$ persist.

If any $j\in B-i$ is absent among the surviving leaves, the
replacement serves $E_j$. Indeed $E_j$ contains $i$ and meets
every survivor. This would put a color outside $L$ at $E_j$,
impossible since repair still holds for the unchanged class
at $a$ and the tight palette at $E_a$ cannot grow.
Thus every $j\in B-i$ survives.

For any other type B center $j$, the original palettes at
$Q+j,Q+i$ therefore agree by equal weights and tightness at
$Q+j$. Now $F_j$ serves $Q+j$ since $r\in Q\cap Q_j$.
Hence it serves $Q+i$ off $j$, forcing $Q_j=Q$ since $Q_j$
misses $B$. Write the common trace as $Z+r$ with $Z$ three
originally ordinary points. If no such class occurs, take
any three originally ordinary points for $Z$. This calculation
only establishes the claim. Use the original cover below.

## Erasing four units

We reduce to [three marks with compensation](three-compensated.md#theorem)
on $m=n-3\ge13$ ordinary points, with $H$ now ordinary.
Use its notation, so the double-mark column $K_i$ omits mark
$i$. First erase the class at $a$ with its unit. Its only
possible deficit, $E_a$, has marked part $12$ and ordinary
triple in $H$, which we may omit.

### Type A

For $z_i\in\{1,2\}$ erase $F_i$ with the unit at $i$, using
ordered repair at $Q_i+i$ to transfer all tight exceptions
$Q_i+y$ with $y$ originally ordinary. This anchor has one
more unit of demand than the sites to transfer. It contains
all of $H$ and has no deficit. The other two possible
exceptional sites are $E_i$ and $Q_i+r$, which we can leave
in deficit.

These erasures can be done successively. Every transfer site
contains $H-i$, so every other selected class of type A
already serves it, by intersection of the four-sets inside $B$.
The classes of types B and C have no name at the anchor,
whose original palette lies in $L$. Previous additions have
an originally ordinary point, and previous drops miss one of
the additions so cannot affect the anchor. Thus all selected
classes still to be erased are unchanged. Repair pays the
drops through $i$ using the erased unit, preserving any prior
loss allowances.

Each $E_i$ has marked part $12$ at $H-i$ and may be omitted.
The other site $Q_i+r$ has ordinary part $H-i$ and omits
$z_i$ among the three marks. These are the allowed further
omissions in columns one and two, at most three distinct
triples of $H$.

For $z_i\in H$, simply erase $F_i$ with the unit. The
four-set $Q_i$ contains $1,2$ and a pair of $H$. The only
possible deficit with all three marks is at $Q_i+r$, one
unit. The other exceptions have marked part $12$ with
ordinary triple different from $Z$. We have at most three
losses at the top in total, and any pair $H-i-z_i$ occurs
at most twice since $i$ is one of the two omitted points.

### Type B

Erase each such class with its unit. Every exception contains
$Z+r$. This affects only column three on four-sets containing
$Z$, or the double-mark sites at $Z$ missing one of $1,2$.
All these sites may be omitted.

### Type C

The remaining selected centers form a set $I\subset H$.
Use [simultaneous repair](joint-repair.md#result) with
$T=\{1,2,3\}$ disjoint from $H$. Each trace $Q_i$ consists
of four originally ordinary points outside $H\cup T$.
All its ordinary extensions $Q_i+y$ require
one name after the erasures. In particular $Q_i+i$ has at
least two names before this last step, and $Q_i-u+i+j$
has at least three for distinct $i,j\in I$ with the same
four-set. Indeed these two sites use respectively one and
two points of $I$ and none of $T$, while each prior loss
uses at least one point of $T$.

This gives ordinary choices at the required anchors. Any new
shortfall is on a four-set $Q_i$ outside $H$ extended by one
mark. For a required entry, the
[extra names opposite a shortfall](joint-repair.md#extra-names-opposite-a-shortfall)
supply exactly the two conditions of the three-mark proof.
Omitted sites need no conditions. All other ordinary choices
can be made freely.

Writing $W'$ for the three remaining weights summed, there
are $n-9+W'$ names left, one fewer than $m-5+W'$. This
contradiction proves the result.
