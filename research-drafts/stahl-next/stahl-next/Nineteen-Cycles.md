# Nineteen points and cycles of variable length

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For every $q\ge1$, $0\le r\le4$ and nonnegative integral
point weights of sum $W$, demand $5q-r+e(S)$ on the five-sets
of nineteen points costs exactly
$$
                         19q-2r+W .
$$
In particular $\chi_{11}(KG(19,5))=49$ and
$\chi_6(KG(19,5))=30$.

In a minimum-mass first failure anywhere in the remaining
interval, every deficient four-set without a five-extension
choice has the following data after singleton deletion, using
the [notation at eighteen](Eighteen.md#the-remaining-fifteen-profiles).
$$
                l=16,\quad a=4,\quad T=44444,\quad z=10 .
$$
Indeed [paying rows](Upper-25-Paying-Rows.md#result) and
[forcing payments with two short rows](Upper-25-Two-Short.md#forcing-two-payments)
exclude $t=a+2$, and [five rows with four units](Upper-25-Five-Rows.md#theorem)
excludes the two cases at fifteen when $t=a+1$.

At nineteen the [required four-set](Upper-25-Five.md#theorem)
has $l\le19-4=15$, a contradiction. This proves the uniform
claim by [the result through eighteen](Eighteen.md#theorem)
and [first-failure reduction](five.md#theorems). As usual
adding stars to make every weight its maximum would turn
a weighted saving into a uniform one. Adding the prescribed
stars to an optimal uniform coloring gives equality.

Here is a second proof of the exclusions needed at fifteen,
and a way to handle two short rows at sixteen and seventeen.
When a center cannot pay, delete it and change the length of
the cycle used for the price.

## Six remaining names

Use the [opposite restriction](Seventeen.md#what-the-prescriptions-must-do)
with $l$ points, $a$ units, $t$ prescribed rows and $z$
unprescribed names. Assign $k=z-6$ of the latter to centers.
The members of an assigned class missing its center are its
exceptions. Pay as many of these $k$ names as possible with
units at their centers, say $h$ payments. The other $k-h$
names have centers carrying no further weight. Delete these
centers and pad with unweighted points to $k-h$ deletions.
There are now
$$
                 L=l-k+h,\qquad A=a-h
$$
points and units, with six unassigned names. On sites avoiding
the exceptions each assigned name is absent or covered by
a paid unit, even if some paid centers were later deleted.

If any point was deleted, at least one prescribed row is
gone, by the original incidence condition. If none was deleted
and some unit remains, pay it by any row containing its point.
Thus in either case it suffices to hide the $t-1$ smallest rows
along with the exceptions. Indeed the actual surviving rows
are at least as large termwise after sorting. An undamaged row
has its original size and a damaged row is absent. We use the
[linear forest schedule](five.md#a-general-cycle-lemma) and
complete its paths to a cycle. On the stable sites only the
six names remain to meet ordinary demand and the unpaid units.

* For $L\ge15$ the ordinary price $L-8$ already exceeds six.
* At $L=14$ two units, possibly coincident, require seven.
* At $L=13$ three units with at most one double require seven.
* At $L=12$ four units require seven. Indeed there are 36
  stable sites, fifteen at each point. Six intersecting
  families cover at most $6\cdot15=90$ incidences, whereas
  $36+4\cdot15=96$ are needed.

For the last three bounds use the
[short-cycle tests](Upper-25-Quartic-Budget.md#three-units-on-thirteen--and-fifteen-cycles),
including the independence bound on twelve. In the applications
below there is always a deletion at these shorter lengths.

## Two triples at fifteen

After [the incidence and payment tests](Residual-Payments.md#larger-orders)
the only case at fifteen with $a=3$ has $T=33444$ and $z=8$.
The eight unprescribed nonstar completions must together have
at least
$$
            3003+3\cdot1001-2\binom{12}2-3\cdot11=5841
$$
members counted with multiplicity. Choose the two largest.
One has size above the triangle size 726 and another has size
at least 697, since even the largest has size at most 876.

Use [the exception theorem on fifteen](wide-fifteen.md#theorem).
The first has at most three exceptions or all exceptions
through one triple. The second has a triple and at most one
additional exception to hide, or is contained in a triangle.
For the latter take a triangle vertex as center and hide
the opposite pair. With $k=2$ we have $L=13+h$ and $A=3-h$,
so the cycle test applies throughout. In the order five-sets,
four-sets, triples, pairs the four schedules for the exceptions
and $3344$ are
$$
              (4,2,3,0),\ (3,2,2,1),\ (1,2,4,0),\ (0,2,3,1).
$$

## The other five-row and six-row tests

For $l=15$, $a=4$ and $T=34444,44444$, choose three large
names as in the replay below. Besides hiding their exceptions
with the four smallest rows, require the exceptions with
those same rows to pass the
[twelve-point loss test](Upper-25-Adaptive.md#six-size-categories).
The [forced payment bound](Upper-25-Adaptive.md#which-payments-are-forced)
then gives $u=6+8-12=2$ and $f=0$ since the unreserved
row has size four. Hence $h\ge2$. Here $L=12+h$ and
$A=4-h$, so the cycle argument applies.

For $l=16,T=224444$ and $l=17,T=234444$ we have $a=4$.
Choose three and four large names respectively, hiding their
exceptions with the five smallest prescriptions. Now
$L=13+h$ and $A=4-h$. The only case with no deletion and
no further unit is $l=17,h=4$. Pay just three of the chosen
names in that case and pay the last unit by an incident
prescription. The same schedule works with one fewer list
of exceptions, and the seven names left are fewer than the
ordinary price nine.

Run `leancap-run python3 -B residual_cycles.py`.
The [checker](residual_cycles.py) starts from the counts
surviving the [adaptive replay](Upper-25-Adaptive.md#replay).
It uses the same exception charges and tries all subcounts
of the indicated size. The numbers of category counts covered
in the order $34444,44444,224444,234444$ are $7,3,3,2$.
It also checks the four schedules at two triples.

Finally, the [sole pattern at $l=18,T=244444$](Residual-Payments.md#larger-orders)
has two copies of the four unit marks and otherwise four
disjoint ordinary rows partitioning the other points.
The checker verifies this. Pay two units by the two copies.
For any surviving ordinary four-set $T'$ and either paid
point $u$, the site $T'+u$ originally needed two names and
could use only one prescription. Thus the
[four protected rows theorem](Upper-25-Four-Protected.md#theorem)
applies and needs twelve unprescribed names, exceeding eleven.
