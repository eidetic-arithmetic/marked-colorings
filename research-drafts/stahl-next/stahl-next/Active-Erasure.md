# When a retained active miss needs no mark

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The rule

Use the partial coloring and matching construction of the
[singleton reduction](Singleton-Transfers.md#keeping-active-rows-in-the-matching).
Assume fewer than 90 misses and the two active conditions,
so every active row is terminal. At such a row $C$, write
$P_i$ for the exterior classes and $U_i$ for the points of
$C$ whose missed replacements are precisely $P_i$.
Put $s_i=|P_i|$, $c_i=|U_i|$.
Call a choice on $C$ direct if we used the ordinary bit at the
omitted pair, including at a blank pair of the same class.
Thus the only exceptions are the reversed choices for
$511,421$.

**On each matching one may simultaneously remove the marks
at all retained active $C$ with direct choices satisfying
either of the following.**

1. The omitted pair is in one class.
2. The omitted pair uses two classes, and every point of
   the third class $P_k$ is paired to a point of $U_k$.

In particular the saving at $C$ in the original units of
the matching average is
$$
        \sum_i\binom{s_i}{2}
          +\sum_{k\text{ direct}}
                    s_i s_j\binom{c_k}{s_k}\big/\binom5{s_k},
             \qquad \{i,j,k\}=\{1,2,3\}.                      \tag{1}
$$
Direct in the second sum refers to the choices omitting one
point in each of $P_i,P_j$. The formula follows since the
matching on the remaining ten points is a uniform bijection
between the other exterior points and $C$.

## Checking the tables

No erased edge is flagged. At a labeled direct pair this
holds by definition. At a blank pair of an active miss it
holds by [the equal colors](Singleton-Transfers.md#keeping-active-rows-in-the-matching).
No erased edge is incident to a blank transversal, so the
full stars and their opposite colored witnesses are retained.

It remains to check the [two-by-two tables](Matching-Squares.md#proof)
when **both rows are unmarked**. The transpose covers columns.
If both rows are colored, the check was already made in the
original construction. Otherwise let one erased row be
$C=A+x$, with omitted pair $ij$ and with $x$ paired to $q$.
The other row is $E=A+q$. Put $B$ equal to the four points
outside $C+i+j+q$. The columns are $B+i,B+j$.

If $q$ is in neither of the classes of $i,j$, then both
columns are colored. When $i,j$ have the same class the
disagreement at $C$ is zero. The other row also has zero
disagreement, since it is colored or an erased active miss
with the same classes at $i,j$ by
[adjacency](Partial-Lists.md#moving-a-representative).
When $i,j$ have different classes, rule 2 says $E$ is
missed. Thus $E$ is also erased, and both rows disagree
at the corresponding common neighbor. The two disagreements
cancel.

### A point in an endpoint class

We can now suppose $q$ is in the class of $i$, say color $a$.
The unmarked row $E$ is colored $a$ or is also erased.
Use [the split notation and graph entries](Winding-Deletion.md#the-incidence-test).
For either active row $C,E$ write $z_{C,u},z_{E,u}$ for
the colored witness bits on the extensions by $u$. For a
colored $E$ simply put $z_{E,u}=x_{E,u}$, its actual bit.

For purposes of summing this table, take the incidence bits
at $C$ to equal the witness bits at $i,q$, and use the witness
bit plus $[a_C(i)\ne a_C(j)]$ at $j$. This respects the
prescribed sum at $ij$. The bit at $q$ cancels in the row
sum. Use the analogous convention at an erased $E$, with
$x$ replacing $q$. In particular the incidence bits at
$C,q$ and $E,x$ agree by the monochromatic split $C+q=E+x$.

Every colored column has zero entries in these rows. Indeed
for $B+i$ the unused pair at $C$ is $jq$, and the difference
of its endpoint colors is exactly canceled by the extra bit
at $j$. For $B+j$ the unused pair $iq$ has equal colors.
The same argument applies at an erased $E$, and a colored
$E$ gives zero by the split equations.

Consider a missed column $G=B+j$. The other column can be
missed only if $j$ is also of color $a$, when its check is
the same with $i,j$ reversed. Put $H=A+i$, opposite $G$
with unused pair $qx$. The complementary palettes at $G$
are those of $C+i$ and $E+i$. The first is the singleton
$a$, and the second contains $a$. In particular $G$ is
inactive, since every exterior vertex of an active row
sees two labels from the other classes.

We claim the sum chosen on $G$ satisfies
$$
  x_{G,q}+x_{G,x}
    =w(G+q)+w(G+x)+z_{C,i}+z_{E,i}.                            \tag{2}
$$
If $E$ is colored, $H$ is colored $a$ since $C-x+q$ is
colored and $i,q$ have the same class in a terminal row.
If the label $a$ were discarded at a special endpoint $x$,
$E$ itself would be marked on $E+i$, contrary to assumption.
Thus the direct entry at $H$ remains. Every common-neighbor
entry retained at $G$ agrees with that entry, since the
endpoint $q$ sees only $a$ and at most two labels remain at
$x$, including $a$. The two witness bits in (2) are those
of $H$ at the corresponding splits, giving (2).

If $E$ is erased, both complementary palettes are singleton
$a$, and $H$ is missed. Every common-neighbor entry at $G$
agrees with (2), since both labels are $a$. At $H$ the
extensions by $x,q$ are monochromatic $a$, so one may use
the sum of the same two witness bits there. All its
common-neighbor entries agree with this sum by the split
calculation. This gives flag zero. In the case of empty
lists use these choices to resolve the ties. The choices
are consistent across tables because they are specified by
the two fixed monochromatic extensions of $H$. If the reverse
choice is required as well, the split equations at the two
nonblank complementary pairs give the same bits.

Finally (2) says exactly that the two graph entries
$R_{C,G},R_{E,G}$ have zero sum. Indeed the incidence at
$G,i$ occurs twice, the two bits on $C+q=E+x$ agree,
and $G+q,G+x$ are complementary to $C+i,E+i$. This
finishes the simultaneous erasure proof.

## Savings on a component

For a type $421$ active miss $C$ let $l_i$ be the number
of active exchanges to class $i$ and use the displayed class
order. In addition to (1) the saving in the list charges is
at least
$$
                             (9 l_2+18 l_3)/5 .                 \tag{3}
$$
Here is a count in units of $1/5$, by conditioning on the
omitted pair and specifying one exterior point paired to the
deleted $x$. For an active exchange $C'=C-x+t$ the two
cases below have exactly the
[two square savings](Singleton-Transfers.md#a-true-singleton-swap-saves-twice).

* When $x$ is paired to $t$, both rows have the same
  disagreement if the two columns are colored. Thus the
  table sum is zero. If a column is missed, no column mark
  was needed in the original list bound for that neighbor.
  For $t\in P_2$ this saves the four choices of omitted
  pair in classes $1,3$, and also the reversed pair using
  the other member of $P_2$ and the singleton. For $t\in P_3$
  it saves the eight choices in classes $1,2$.
* When $t$ is omitted along with $u$, pair $x$ to $q$
  so $x,q$ are the two smaller classes at $C'$. Then $C'$
  is reversed, and its direct opposite is a marked column.
  For $t\in P_2$ take $q$ the singleton and $u\in P_1$
  for four choices. For $t\in P_3$ take $q\in P_2$ and
  $u\in P_1$ for eight choices. Also take $q,u$ distinct
  in $P_2$ for two choices, now reversed at $C$ too.

All are distinct entries of the upper bound at $C$. The row
class of $x$ identifies the target when it is in the omitted
pair, and distinguishes the two cases. A matched common
neighbor and an omitted pair thus never pay twice. In the
second case the column is colored by the unequal classes
at $C'$, and remains marked after the erasures.

In particular for $421$ with any active singleton exchange
we have $c_3,l_3\ge1$. Equations (1) and (3) save at least
$7+8/5+18/5=12.2$, more than the excess $6874/600$.

For $331$ no reversals are used. The first of the two square
savings gives $(3l_1+3l_2+9l_3)/5$ in addition to (1).
Thus its excess in units of $1/600$ is at most
$$
  6514 -1080(c_3+l_3)-360(l_1+l_2)
        -180\left(\binom{c_1}3+\binom{c_2}3\right).
$$
All savings apply to the same matching estimate as in the
[singleton reduction](Singleton-Transfers.md#the-reduction),
with the same inactive row bounds.
