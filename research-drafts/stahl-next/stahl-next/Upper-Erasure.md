# Erased centers among six units at 26

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure on 26 points with six unit marks, take maximal classes. There are no $M_{40}$ or $M_{43}$. More generally, fix a mark $y$, and call the other five marks $T$. Neither of the following lists can contain all the members of a class missing $y$.

* Extensions of a fixed ordinary four-set $Q$.
* Sites with exactly four marks of $T$, together with extensions by ordinary points of a single four-set consisting of three marks of $T$ and one ordinary point.

This also gives the [four-exception conclusion for a split](rainbow-erasure.md#a-split-exception) at 26. The proof deals with the two possible locations of $y$ in the [rainbow pair](five-squares.md#theorem).

## A finite test with one whole column missing

Use four matched points in the [joint rainbow test](Rainbow-Joint.md#finite-lemma), with sides $X,B$ of size four and five unit marks $T$. Each point is matched to one slot in each side, bijectively within each side. Allow at most **three** additional forbidden pairs, each from a matched point to a slot in $X,B,T$. Keep the five-sets using at most one side, avoiding all matched and additional pairs, and having at most two marks. Discard even the entire column of five sites $X+i$ for $i\in T$. These sites cannot have palettes in nine names supplying one plus the number of marks, disjoint at disjoint sites.

For replay install `python-sat==1.9.dev27` and run

~~~bash
leancap-run python3 -B upper_damage.py
~~~

Pad to three additional pairs and permute the four matched points with their slots and the five marks. The [enumeration](upper_damage.py) gives 180 representatives. It uses the [damaged-side clauses and propagation check](rainbow_damage.py) on each. Bits 0–3 label $X$, 4–7 label $B$, 8–12 label $T$ and 13–16 label the matched points. The checker reserves disjoint palettes of lengths two, three and three on a column of $B$ and two further pairwise disjoint sites. This uses trimming and permutation of the names. The required clause for a palette of length $d$ demands a name in each $(10-d)$-subset. Every disjoint pair of sites forbids every common name. Glucose produces contradictions, with each non-deletion line checked by MiniSat propagation under the negation of the line until contradiction.

We also use the following smaller test. Take **three** matched points, no additional pairs, and allow at most three marks. In place of $X$, damage a four-set $Q$ formed by replacing one, two or three matched slots of $X$ by the respective outside points. Discard all sites containing $Q$. The remaining sites again cannot have such palettes in nine names. The same replay checks the three cases by the same clauses, using just bits 13–15 as outside points. There is one case per number of replacements by permutation of the matched points.

## Ordering the surviving points

Use the [ordered repair at a common four-set](rainbow-columns.md#erasing-the-sixth-mark) in the first case, and [repair at the three retained marks](rainbow-erasure.md#a-class-at-the-sixth-mark) in the second. Both produce a rainbow pair $X,B$ with nine common available names $P$ in the following sense. There is an indexed name $c_v$ for each point $v$ outside $X,B,T$, serving $X+v$ and $B+v$. All other names belong to $P$. On sites using at most one side an indexed name requires its index. On ordinary sites using at most one side no name of $P$ is possible. Here ordinary in the repaired system includes $y$.

Write $R_0$ for the originally ordinary points outside $X,B$. Use the [mixed ordering](rainbow-columns.md#ordering-after-the-transfers) in the first case and the [original ordering](rainbow-erasure.md#ordering-only-original-ordinary-points) in the second. Each step has a witness $E_v$ missing its index and meeting both sides, with every point of $E_v\cap R_0$ earlier than $v$. No deletion in these arguments leaves fewer than thirteen points.

In the first case every tested membership of an indexed name with index in $R_0$ belongs to its chosen family. Indeed for $v\in Q$ the family is the repaired one. For $v\notin Q$ any new member uses $Q$ and its name already occurs on short sites $Q+i$, $i\in T$. If the member avoids $B$, then $Q+i$ misses $B+v$, impossible. Likewise for $X$. All possible shortages are at sites $Q+i$, with at least two short indices, and the chosen name at $Q+y$ remains on every short site.

In the second case all memberships with at most two marks of $T$ are original. For $y$ outside both sides, replace $y$ in each witness containing it by any one fixed mark of the three retained marks in the four-set. This is the [replacement in the joint test](Rainbow-Joint.md#erased-centers-on-21-ordinary-points). A newly added member missing the original witness can occur only if that witness contained $y$, and it contains the replacement mark. Thus even through three marks the test on the sides, $R_0$ and $T$ uses the modified witnesses. There are no shortages there. When $y$ is on a side, use just the original witnesses and at most two marks in this second case.

In all these tests an indexed name present at a site needs its index and a witness contact. The index lies in $R_0$, since $y$ if outside the sides is omitted from tested sites. In particular [ordinary completion](rainbow-exceptions.md#independent-points-and-the-equality-case) applies on each side. Choose the last remaining index and discard it with its predecessors in $R_0$, repeating until there are none. The selected $r$ points are independent and can be matched along witness contacts into each side. Each discard removes at most four points and each unselected point costs a witness contact. Thus
$$
 \lceil |R_0|/4\rceil\le r\le 4,\qquad
 \text{additional contacts}\le 4r-|R_0|.
$$
With the selected points, a site avoiding the forbidden pairs and using at most one side has only $P$ available. This is exactly the situation of the joint tests when the demands on the tested sites are intact.

## Locating the erased point

If $y$ is outside both sides, then $|R_0|=12$. A possible short site in a test in the first case avoids one side, say $B$. Its four-set $Q$ avoids $B$, so $Q+y$ is ordinary and also avoids $B$. The name chosen there must be indexed. It occurs on the short site too. Hence the short site cannot be in our test, which excludes indexed names. This argument works even if the index lies in $Q$. It also protects
both whole columns $X+i$ and $B+i$ used for reservations. These
avoid all forbidden pairs since they use no outside index.

Thus use the [joint test with three matched points](Rainbow-Joint.md#finite-lemma) and up to three marks. There are either three points with no extra contacts, or four points with at most four extra contacts. In the latter case some triple has at most two extras unless all four have one each. These alternatives give the contradiction by the [joint argument at 25](Rainbow-Joint.md#conclusion), including its common-mark case.

Suppose now $y$ is on a side. Then $|R_0|=13$ and there are four matched points with at most three extra contacts. The test omitting the whole column at $X$ settles the second case, and the first whenever $Q$ is a side, interchanging sides if necessary.

## A damaged trace mixing slots and outside points

Only the first case with $y$ on a side and $Q$ equal to neither side remains. Let $D$ be the four matched points. If a short site can occur in a test, then $Q$ lies inside one side together with $D$ and avoids all forbidden pairs. Orient this side as $X$. Its four slots are paired with $D$, so $Q$ is formed by replacing some slots by their matched outside points.

If there is no such damage, use the three points with fewest extras, at most two altogether, and apply the joint test. This also suffices for $Q=D$ since no tested triple uses all of $D$. We may suppose $1\le |D\cap Q|\le 3$.

* If the three extra contacts all belong to one point, omit that point. There are no remaining extras. When $Q$ survives, the smaller test above applies. Otherwise use the original joint test.
* In every other case omit any one point in $Q\cap D$. The resulting three-point test sees no damage. Use the original joint test for at most two extra contacts and the [123 additional triples](Rainbow-Joint.md#order-24-with-five-units) for three contacts distributed over at least two points, unless the three extras are all the same mark $i$.

In this last case the omitted point had no extras. Reserve $X+i$, which is intact since $X\ne Q$. Its two names belong to $P$. On the twelve points $B\cup D\cup (T-i)$ use the four matched pairs at $B$ and pair the four marks arbitrarily. Every five-set taking at most one point per pair avoids $X+i$ and all forbidden pairs. It contains at most two marks, and it misses at least one point of $Q$ since $Q$ meets $X$. Thus seven names suffice, contradicting the [matching price of eight](matching-cube.md#theorem).

For a replay of the joint tests used here, run the first two scripts as well as the new checker.

~~~bash
leancap-run python3 -B rainbow_joint25.py
leancap-run python3 -B rainbow_joint24.py
leancap-run python3 -B upper_damage.py
~~~
