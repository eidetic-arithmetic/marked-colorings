# A tight matching with several omissions and no layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The restriction at 52

Let $D$ consist of 52 five-sets on twelve points, allowing
repetitions, and suppose every perfect matching retains at
least twelve occurrences. A retained site takes at most one
point per pair. It omits a unique pair. Call a matching
**tight** if it retains exactly twelve occurrences. These
exist since the mean retained is $416/33<13$.

**Some tight matching has at least two different omissions
and contains no [layer](Layer-Return.md#the-conditional-bound).**
This holds without any coloring hypothesis. It strengthens
the [covering bound](Matching-52.md#an-abstract-covering-theorem)
by distinguishing the cases of equality. In the
[cycle construction](Cycle-Cover.md#construction), all 8,820
tight matchings have this property.

Here is a more quantitative version. Write $k$ for the largest
multiplicity of an omission on a tight matching and use
$P=3W+S$ from the [signed counts](Simultaneous-Pairings.md#the-signed-counts)
of all twelve occurrences. At an omission $i$ of multiplicity
$k$, let $b$ count the other pairs on which **both** ends
occur at least three times among these $k$ sites. Some tight
matching satisfies one of
$$
     k\le9,\qquad
     10\le k\le11\ \text{ and }\ P+6b\le60.                    \tag{1}
$$
One always has $P\le60$. The remaining issue for the
[marked problem](Eleven-Deficits.md#the-bounds) is whether
its colors can produce (1). At a total of 52 the case of
a minimum below twelve is already excluded there.

## When a switch must cost extra

Fix a tight matching $M$. For coordinates $i,j$, each of the
two re-pairings removes one sign-product class among retained
sites choosing from both. Exactly the same outside occurrences
enter for both choices. Call $d$ the number of coordinate
pairs for which **at least one** switch removing a largest
class must give a matching retaining at least thirteen.

Let $A$ count occurrences containing exactly one pair of $M$.
The [single and simultaneous switches](Simultaneous-Pairings.md#proof-by-two-opposite-choices)
give
$$
      4A\ge120+W+2d,\qquad 24\cdot52\ge69\cdot12+12A+S.
$$
Indeed the common number entering pays for a largest removed
class and at least one more for each of the $d$ pairs.
Consequently
$$
                            P+6d\le60.                          \tag{2}
$$
At equality every partition into three pairs of coordinates,
and **every** pair of opposite switch choices minimizing the
average survival from the twelve, gives two tight matchings.
This follows because the simultaneous bound sums fifteen
averages each at least twelve. For each partition the other
occurrences have the same average for every opposite choice.

Suppose now $k\ge10$ on every tight matching. Switching $i$
with a pair counted by $b$ retains all $k$ occurrences omitting
$i$. They split between the two new omissions according to
the end selected on that pair. Each group has size at least
three. No omission can reach ten in a total of twelve.
Hence both switches give at least thirteen and $d\ge b$.
If (1) fails everywhere, (2) forces **every** tight matching
to have just one omission.

## Ruling out a single omission everywhere

Assume this last conclusion. Fix a tight matching with omission
$i$ and project its twelve words of length five onto the
sixteen classes modulo simultaneous sign reversal. Write $a_x$
for the multiplicities on these classes. The fifteen nonconstant
characters on the quotient are the ten products of two signs
and the five products of four. Their unnormalized sums $s_\chi$
are the ten $w_{uv}$ off $i$ and the five $q_{iu}$. All other
entries vanish. Each partition has just one potentially
nonzero $q$, so
$$
      P=3\sum_{\chi\ne1}|s_\chi|,\qquad
      16a_x=12+\sum_{\chi\ne1}s_\chi\chi(x).                   \tag{3}
$$
An empty class proves $P\ge36$. A repeated class gives
$P\ge60$. If any coordinate takes both signs, switching it
with $i$ retains all twelve and gives two omissions, forcing
at least thirteen. If no coordinate varies, $P=540$.
Thus (2) rules out repetitions.

Twelve distinct classes require at least four varying coordinates
since three vary over only eight words. This gives $d\ge4$,
hence equality in (2), $P=36$, and exactly four varying
coordinates. The fifth is constant. Every $|s_\chi|\le4$ by
summing instead over the four missing classes. Orthogonality
gives
$$
   \sum_{\chi\ne1}s_\chi^2=16\cdot12-12^2=48
             =4\sum_{\chi\ne1}|s_\chi|.
$$
Thus exactly three sums are nonzero, of absolute value four.

Pick a varying coordinate $u$ with $q_{iu}=0$. Partition into
the block $i,u$ and any two other blocks. All three $q$ values
vanish, so **every** simultaneous switch gives a tight matching
by equality in (2). Sort the twelve sites by the two sign
products in the other blocks. Some product class has at least
three members. For a fixed sign at $u$, the two products and
the constant coordinate allow only two words, so this class
uses both ends of $u$. Choose the switches retaining that class.
The survivors omit two different new pairs in the block $i,u$.
This contradicts the single omission property and proves (1).

## Why a layer cannot qualify

Suppose the matching contains a layer omitting $i$. Orient
the five other pairs with the designated ends positive. On
the layer $w_{uv}=-2$ for all ten pairs outside $i$ and
$q_{iu}=2$ for all five $u$. For any list we have
$$
  P\ge 3\left(-\sum_{u<v,\ u,v\ne i}w_{uv}
                            +\sum_{u\ne i}q_{iu}\right).
$$
Indeed in each partition $\sigma_G\ge |q_{iu}|$ for its
block containing $i$, by fixing the sign on that block and
averaging the other two. The expression in parentheses is 30
on the layer. Each extra site selects $r=4$ or $5$ ends on
these five coordinates. With sum $s$ and product $p$ of their
signs, its contribution is
$$
   (r-s^2)/2+
   \begin{cases}
       p & r=4,\\
       ps & r=5.
   \end{cases}
$$
This is at least $-5$ in each case. Thus $P\ge60$. Each of
the five coordinates splits the layer four against six, so
$b=5$. Neither alternative in (1) holds. In fact (2) forces
a tight neighbor at every switch with the omitted coordinate
that removes a largest class, and each such neighbor has
$k\le8$.
