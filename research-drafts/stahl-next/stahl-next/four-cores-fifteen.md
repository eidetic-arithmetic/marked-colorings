# Four lists at two unit marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) on fifteen
points with **five unit marks**, let $x,y$ be two marks. Choose
four distinct maximal classes, two at $x$ and two at $y$. The
exceptions at an assigned point are the members missing it.

**At least one of the four lists has no common four-set.** In
particular this holds for the four large classes at the
[two surplus points](unit-surpluses.md#result). The assertion
needs no lower bound on the class sizes.

The proof uses [five pairs on thirteen points](paired-thirteen.md#theorem).
Run `leancap-run python3 -B paired_thirteen.py` for its finite
check. The key is to pair only ordinary points, even when some
of the four-sets contain marks.

## Which four-sets may meet

Suppose each exception list has a common four-set, called its
core. At $x$ write such a list as $R+v$ for varying $v$.
There are **at least two distinct** marked leaves $v$ outside
$R+x$ such that
$$
                        P(R+v)=P(R+x),
$$
where $P$ denotes the entire palette on the site. Indeed use
[repair at a common trace](repair.md#exceptions-through-a-common-trace).
A survivor must be tight with $P(R+x)\subseteq P(R+v)$ and
$e_v\ge e_x$. All marks have weight one, so inclusion is equality.
Only one survivor would admit repair as well, since $R+v$ has an
ordinary point. An empty list would allow erasure of the class
and one unit immediately. This proves the claim and shows that
$R$ contains at most two marks.

**Two cores at the same point are disjoint or equal.** If they
meet, the union of their exception lists is intersecting. By
[nesting](laminar.md#a-nesting-lemma-at-any-one-point) one can
put the intersection of the lists in one class and the union in
the other without changing any counts. Distinct cores would leave
at most one common exception. This allows erasure by
[one-exception repair](repair.md#one-exception), which does
not require maximality.

Discard any core containing the other assigned point, since we
will delete both points. **A remaining core with two marks is
disjoint from or equal to every other remaining core.** To see
this take such a core $R$ at $x$. There are just two possible
marked leaves, $y$ and one other mark $z$. If a class at $y$ has
core meeting $R$, all its exceptions meet $R$, so it contains
$R+y$ by maximality. The palette equalities put $R+x$ and $R+z$
in that class as well. Both miss $y$, so its core is $R$.

## Matching the ordinary points

In each core with two marks take the edge on its two ordinary
points. Suppress repeated prescriptions. For every other core
choose a triple of its ordinary points. The triples come in
two groups of at most two, with the triples in each group
disjoint. They avoid the edges already taken.

If two triples share a pair, use that pair. It misses every other
triple since these two are in different groups. Continue on the
remaining triples. Otherwise any $k\le4$ triples have union of
size at least $3k-\lfloor k^2/4\rfloor\ge2k$, by counting just
the intersections across groups. Hall's theorem with two copies
of each triple gives disjoint edges hitting all of them.

Complete to five pairs on the ten ordinary points. Delete $x,y$
and the four classes. No lost site taking at most one point
per pair remains. There are three free points, all marked, with
seven names left from the original eleven. The five-pair theorem
requires eight. This proves the assertion.
