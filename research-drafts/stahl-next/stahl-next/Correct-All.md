# Correct every erroneous pair before reading the extras

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Moving the errors](Correcting-Owners.md) · [Transfers](Pilot-Transfers.md)

## An exact bound on one matching

Let a binary palette on a middle Johnson layer have Hamming
distance at most $2s+1$ on each exchange, $s\ge0$ integral.
Take a matching cube with $n$ varying pairs and designate
$2s$ labels per pair, all lists disjoint. Compare each
designation to either orientation of the bit of its own
pair. Let $e$ list the error bits and $e_i$ count the
errors at pair $i$. Let $F$ be **any** list of additional
labels. Only on this cube assume

1. $e_i(x)+e_i(x^i)\le1$ on each $i$-edge.
2. Whenever a moving designation fails to change, no
   nonmoving designation changes.
3. On every step at most one label of $F$ changes.

Suppose all designations and all labels of $F$ are opposite
at opposite cube corners. Then
$$
                              |F|\le1 .                         \tag{1}
$$
In particular for a complete matching this gives the sharp
$2sn+1$ total when the three conditions hold with all
remaining labels in $F$. The hypotheses concern just one
matching, and impose no small mean error. The identity of
a changed extra may vary even on parallel edges with the
same erroneous designation.

### The correction

Call a step bad if some moving designation fails to change,
good otherwise. On a bad $i$-step exactly one error at $i$
is created or removed, with no change of other errors by
hypotheses 1 and 2. On a good step the moving error counts
are both zero, and among all nonmoving errors and extras
together at most one bit changes.

Let $E(x)$ be the set of pairs in error and set
$$
           P(x)=x^{E(x)},\qquad Z(x)=F(P(x)).
$$
Here a set of superscripts means flipping all its pairs.
Correcting any currently erroneous pair removes just that
error. Thus $P(x)$ has no errors and the corrections can
be carried out in any order. On a bad edge the two corrected
points coincide. On a good $j$-edge $xy$, correct all
errors common to both ends. The new edge still moves $j$
and still has no errors on $j$, so it remains good. If
any error remains it is on exactly one end and consumes
the only nonmoving change. The two new $F$-lists then agree
before that last correction. By hypothesis 3,
$$
                    D(Z(x),Z(y))\le1                           \tag{2}
$$
on every edge. Also $Z$ is opposite at opposite corners.

### Shifting a whole square by one common set

We prove that every square of $Z$ traces stays and immediate
reversals. By (2) the only obstruction is a square alternating
two distinct bits of $F$, with each diagonal at distance two.
Suppose one exists, in directions $i,j$. All four original
steps must be good, since a bad step gives a stay. Thus
there are no errors on $i,j$ at any corner.

The raw list $(e,F)$ takes steps of length at most one on
this square. It cannot alternate two distinct bits: those
changes would concern only labels off the designations of
$i,j$, with their comparison signs fixed on the square.
Both full diagonals would then have distance $4s+2$, using
the $4s$ moving designations and the two additional changes.
This is excluded by [the common Johnson neighbor](Complete-Fold.md#the-last-square).
Consequently either some two opposite corners agree on
$(e,F)$, or the cyclic word consists of $u,u,v,v$ for
two adjacent raw values $u,v$.

In the second case, if the error sets are equal throughout,
shift the whole square by their common set. This gives an
error-free square alternating the two extras, again impossible.
Otherwise the two error sets differ by one pair $k$ off
$i,j$. Shift the square by their intersection. This removes
exactly the common errors, so one side is error-free and
both corners on the opposite side have just the error at
$k$. All four shifted steps are good. The two transverse
steps must spend their nonmoving change at $k$, with $F$
unchanged. On the error-free side the extras are the
corrected readings, so they differ by one bit. Thus the
opposite side also changes this bit, giving the forbidden
alternation of the extra with the error at $k$.

It remains to consider two opposite corners $x,z$ agreeing
on $(e,F)$.

Flip the common set $E(x)=E(z)=A$ at **all four corners**.
The shifted $x,z$ are $P(x),P(z)$, without errors and
with extras $Z(x),Z(z)$ at distance two. Write $y$ for
either intermediate corner. It had no error on $i,j$,
and its error set differs from $A$ by at most one pair.
There are three possibilities for the shifted $y^A$.

* If $E(y)=A$, this is $P(y)$.
* If $E(y)=A\cup\{k\}$, exactly one error remains at $k$,
  off $i,j$.
* If $E(y)=A\setminus\{k\}$, the shifted point is $P(y)^k$.
  On this step from the error-free $P(y)$, either there
  is just a moving error at $k$, or the step is good and
  introduces at most one nonmoving error. In the latter
  case, if an error is introduced then $F(y^A)=Z(y)$.

In fact there is no error at $y^A$. An error off $i,j$
would force both incident shifted steps to be good, each
spending its extra change on that error. This would give
$Z(x)=Z(z)$. An error on $i$ or $j$ must be the nonmoving
error in the last case, so $F(y^A)=Z(y)$. The incident
step in the other square direction is good and spends
its extra change on the error, giving $Z(y)$ equal to one
of its neighbors. Both conclusions are impossible.

Now $F(y^A)$ differs from $Z(y)$ by at most one and is
a common neighbor of the distance-two pair $Z(x),Z(z)$.
The only two common neighbors in a Hamming cube differ
by two, so $F(y^A)=Z(y)$. This holds for both intermediate
corners. The shifted square is therefore error-free and
alternates the two extra bits, the same forbidden diagonal
configuration as before. This proves the claim.

### Ending on a tree

Lift $Z$ to the tree of reduced walks in its image graph,
as in [clean coding](Block-Refreshment.md#the-case-of-a-clean-cube).
Equivalently root at one cube corner, append each traversed
nonconstant edge to a walk and cancel immediate reversals.
The answer is independent of the cube path since swapping
consecutive distinct flips is allowed by the square claim.
Two neighboring lifted vertices are equal or adjacent.

Complementing the cube and the lists induces an isometric
involution of the finite lifted image. Indeed the tree
distance between two lifted points is the length of the
reduced image walk along any cube path between them.
Complementation preserves those lengths, so induces a
well-defined isometry. The image is a connected subtree.
Its center is a vertex or an edge, so some vertex is taken
to itself or a neighbor. Projecting down, an $F$-pattern
and its complement have distance at most one. This gives
(1).
