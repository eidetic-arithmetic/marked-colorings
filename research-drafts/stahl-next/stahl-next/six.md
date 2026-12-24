# The cost of sharing a triple

The unmarked bound of 27 below now has three separate sufficient hypotheses.

* [Eight exceptions](#eight-exceptions-and-a-second-count-of-profit) permits a mixture of triple majorities and classes of diversity at most eight.
* [Common triples](#three-mutually-intersecting-transversal-pairs-suffice-with-no-diversity-cap) permits arbitrarily many exceptions sharing a triple in each centered class, mixed with majorities.
* [One majority on ten points](#one-majority-two-unrestricted-families-and-a-second-equality-pattern) leaves both other classes unrestricted and classifies the two possible shapes of the missed sets at equality.

These hypotheses cannot simply be mixed across theorems. In particular, after maximal enlargement a strict unmarked improvement needs both a nonmajority class of diversity at least nine and a class with at most two transversal pairs. They could be different classes. The [marked search](#search-for-a-strict-improvement) is exploratory. The unrestricted minimum remains between 6 and 27.

## Six exceptions

For $n\ge8$, take $n-7$ intersecting families of four-sets. Suppose each is contained in a triple majority or has a center outside at most six of its members. Then at least **27** sets are missed. The three disjoint majorities and added stars attain this for every $n\ge10$. This doubles the diversity allowance in [the earlier theorem](triangle-radius.md). No marks are allowed.

Restrict away star classes and their centers as before. Both alternatives persist (a majority losing a point becomes star-contained). Complementary pairs give 35 at eight. A strict improvement with no stars has $n\le18$ by the [nonstar profile bound](radius-core.md#residue-three) and [order 19 exclusion](endpoints.md). These bounds apply to the actual nonstars. Their maximal enlargements used in the bounds need not preserve the diversity restriction.

Designate $j$ majorities and $H=n-7-j\le11-j$ centers with repetitions. Outside the centers are $m\ge7+j$ core points. Call a core set independent if it takes at most one point of each designated triple.

## When a matching fails

First take $m=7$. There are no majorities and all centers are distinct. Count the 35 core sets and also all sets with exactly one center. For class $i$ let $a_i,b_i$ count its exceptions of these two kinds respectively, and let $f_i$ count sets through its own center and three core points absent from this class. The misses in this collection number at least
$$35-\sum_i(a_i+b_i-f_i).$$
A core exception forbids the complementary triple at its center, so $f_i\ge a_i$. Call a class profitable if its summand is positive. It has $b_i>0$ and $f_i\le5$.

An exception with another center and core triple $T$ forbids all four triples disjoint from $T$. Two distinct triples give at least seven prohibitions since their neighborhoods intersect in at most one triple. Thus there is only one such $T$ per profitable class. Among its core exceptions at most $f_i-4$ can fail to contain $T$, by taking complements. Hence at least
$$a_i+b_i-(f_i-4)\ge5$$
distinct exceptions contain $T$. Every member of this class meets $T$, since four points cannot hit five different fourth points. Its profit is at most two.

Now count sets with **two** centers. For every two profitable classes whose triples intersect, at least two core points lie outside their union. Adjoin two such points to the two centers. Neither class can take this set. Distinct pairs give distinct sets, and any coverage must use an exception omitted from the first count. A class with any such exception has $f_i\ge\binom53=10$, since that exception uses at most two core points. Even after charging all six exceptions it contributes no positive profit.

Among $g$ profitable classes the disjointness graph of their triples is triangle-free on a seven-point ground. Mantel's bound therefore gives at least
$$35-2g+\binom g2-\lfloor g^2/4\rfloor\ge27$$
misses in the enlarged collection. This is the reason to keep the second layer of centers.

## The remaining cores

Call a center good if it occurs once and lies in no designated triangle. With $s$ missing triangle vertices counted with multiplicity across the traces, at most
$$B=\min(11-j,2(m-7-j)+s)$$
classes with centers are bad. Indeed each repeated center of multiplicity $r$ costs at most $2(r-1)$ classes.

Run `python3 six.py`. For each core with $m\ge8$ the checker establishes one of two certificates.

1. There are at least $27+6(11-j)$ independent four-sets. Only exceptions can cover these.
2. After repeatedly removing independent triples with fewer than six disjoint remaining partners, there is a matching of $27+6B$ independent four-sets to remaining triples by disjointness.

In the second case count the matched four-sets together with every remaining triple extended by any good center. All avoid every majority. In each good class first replace its counted core exceptions by their matched triples, then greedily replace its other counted exceptions by disjoint remaining triples, without repetition inside this class. Six choices suffice. Adjoining its center produces distinct counted sets forbidden in this class and available only to exceptions elsewhere. Thus every counted good exception adds one distinct obligation beyond the initial matched sets. Bad classes can pay at most $6B$ obligations, as their regular members lie outside the collection. This leaves 27 misses.

For completeness the enumeration adds each triangle trace by selecting old vertices and appending fresh ones, allowing sizes zero through three. Sorted incidence masks modulo permutation of the triangle indices preserve every needed datum. Pad with isolated points. Each missing vertex reduces the edge budget by at least one, so the [affine price test](triangle-radius.md) at $3j-s$ edges can certify the first alternative even partway through generation, using only losses already incurred. The surviving trace counts in increasing $(m,j)$ order are 1, 4, 2, 15, 7, 81, 16, 399, 1822. The checker uses the earlier price and independence routines. It does not reprove the order reduction.


## Seven exceptions

**The same sharp bound holds with seven in place of six.** Use the same order reduction. Run `python3 seven.py` for the matching proof with threshold seven and the same bad-center allowance multiplied by seven instead of six. The finite test omits the following two cores, handled below. At $(m,j)=(13,6)$ fill out all partial traces to triples. The program generates every five-triple prefix modulo relabeling without price pruning, then tries all 286 last triples via bit masks of covered four-sets. The minimum independent count is 87, exceeding $27+7(11-6)$.

### Seven points

Repeat the first argument. Positive profit implies $f_i\le6$, so two distinct external triples are still impossible. Five extensions still force every member to meet the one triple. Profit is now at most three. Two-center exceptions still force ten absences.

Write $d_x$ for the multiplicities of the seven points among the $g$ profitable triples. A pair with intersection size $r$ forces $\binom{1+r}2\ge r$ two-center holes. Thus the total misses are at least
$$35-3g+\sum_x\binom{d_x}2\ \ge\ 35-3g+((3g)^2/7-3g)/2.$$
The quadratic has minimum $35-63/8>27$. This counts multiple holes from a single pair of centers, which the earlier triangle-free estimate discarded.

### Eight points and one full majority

All centers are distinct and outside the majority triple $M$. Write $F$ for the five other core points. Count only the 30 core sets of type $1M+3F$ and sets through one center with triple of type $1M+2F$. Define $a_i,b_i,f_i$ using just these sets. A counted core exception forbids both triples with the complementary free pair and either different majority point. Each forbidden triple occurs for at most two core exceptions, hence $f_i\ge a_i$.

A profitable class needs a counted exception with another center and triple $T$ of type $1M+2F$. Its six forbidden triples are exactly the product of the other two majority points and the three pairs on the remaining three free points. Distinct $T$ give distinct products. Since $f_i\le6$, these are all the prohibitions. Every counted core exception must contain $T$, since both of its prohibitions belong to that product. Thus all seven exceptions counted for positive profit contain $T$, and profit is one. Again every member meets $T$.

Any pair of profitable centers forces a hole through those centers. Outside their two triples there is a free point and at least one further core point. Take these two points. This avoids the majority and both classes. An exception containing at least two centers forbids at least nine counted triples (deleting two free points leaves nine, deleting one of each leaves twelve and deleting two majority points leaves ten). Such a class cannot profit even charging every exception. The total is at least $30-g+\binom g2\ge29$.


## Eight exceptions and a second count of profit

**The theorem holds with eight exceptions.** The point count by itself now falls short. We use the fact that every saved core set must put its complement somewhere else.

### Seven core points

Write $L_i$ for the distinct triples occurring in exceptions of class $i$ with exactly one other center, and $L$ for their union. Call them labels. Independently of diversity, the number of misses on the first two layers is at least
$$35-|L|.$$
Indeed for each triple $S$ outside $L$, either its core complement is missed or a class taking that complement cannot take its own center with $S$. No other class can take the latter without using label $S$. These witnesses are distinct. A strict improvement requires at least nine labels.

Let $c_i$ count exceptions with at least two centers and put $p_i=a_i+b_i+c_i-f_i$. If we exhibit $P$ distinct two-center sets absent from both their centered classes, then misses number at least
$$35+P-\sum_i p_i.$$
The exceptions counted by $c_i$ have already been allowed to cover those sets. Any $c_i>0$ forces $f_i\ge10$, hence $p_i\le-2$.

Call the $g$ classes with $p_i>0$ profitable. Each has a label, $4\le f_i\le7$, and $p_i\le4$. We first show that it has a triple $T_i$ such that **every member with its own center, one further center and two core points meets $T_i$**.

With one label the five-extension proof above works unchanged. Two labels force at least seven forbidden triples. Three force at least nine by inclusion-exclusion, since distinct four-element neighborhoods overlap in at most one triple. With two labels we must have $f_i=7$ and eight exceptions. Every core exception contains at least one label, by complementing the seven prohibitions. Hence one label has at least four distinct extensions. A set of the specified type avoiding that label can hit at most three extension points because its own center is unavailable. This proves the claim.

For profitable pairs count all two-center sets with core pair outside both triples. Their number is
$$P_0=\sum_{i<j}\binom{1+|T_i\cap T_j|}2\ \ge\ Q(g),$$
where $Q(g)$ is the sum of seven binomial coefficients $\binom d2$ for the balanced distribution of $3g$ incidences. A strict improvement requires
$$\sum_{p_i>0}(4-p_i)+\sum_{p_i\le0}(-p_i)+(P-P_0)
\le 4g-9-P_0.$$
For $0\le g\le11$ the only nonnegative upper bounds $4g-9-Q(g)$ are respectively $1,2,2,0$ at $g=3,4,5,6$. In particular two labels in a profitable class are now impossible since profit one costs three units. Its only label is $T_i$.

Consider a label $S$ outside the profitable list. It intersects at least two profitable triples. Otherwise $g-1$ of them lie in the four-point complement of $S$. For $g\ge4$ their pairs alone cost at least $3\binom{g-1}2>4g-9$. For $g=3$ the pair costs at least three, exhausting the allowance. These two triples must then have union of size four and the third must be disjoint from both, making it $S$ itself.

An occurrence of $S$ in class $i$ includes one other center. Pick a profitable class $j$ meeting $S$ in its label and different from that other center. The two centers $i,j$ with a core pair outside $S\cup T_j$ give another prohibition, by disjointness from the occurrence and the defining property of $T_j$. Count one such set per outside class supplying any new label. All are distinct and additional to $P_0$.

Thus at most two classes supply new labels. Each such class has $p_i\ge-1$ after paying for its prohibition, so $f_i\le9$. Four labels would force at least $16-6=10$ prohibitions. If two classes supply new labels both must have $p_i=0$, hence at most two labels each. For $g=3,6$ this already contradicts nine labels. For $g=4,5$ the only remaining numerical possibility is five profitable classes and two suppliers with two labels each. Both units are spent, so every $c_i=0$. Consequently all $P_0\ge9$ two-center prohibitions are actual misses in addition to the $35-|L|$ first-layer bound. This finishes the contradiction.

### Other cores

For the full majority on eight core points use the same 30-set count. Two different six-element products overlap in at most three elements (different majority points) or two (different free pairs). Thus $f_i\le7$ permits only one label. Of the $a_i$ core exceptions, those missing this label each use at least one prohibition outside the product. If $f_i=7$ there is only one outside prohibition, used by at most two core exceptions. Hence at least six extensions of the label remain in this case, and at least seven when $f_i=6$. Each profitable class forces the same pair holes as before. Two-center exceptions still cost at least nine prohibitions. The result is $30-2g+\binom g2\ge27$.

For a trace consisting of a pair on eight core points there is one bad center and at most nine good ones. The checker matches 44 core sets with minimum remaining triple degree seven. Use the earlier greedy replacement in good classes, dropping at most one counted exception per good class to meet the degree guarantee. This leaves $44-8-9=27$. Run `python3 eight.py` for this and all remaining finite checks. The 13-point minimum 87 still suffices.


## Three mutually intersecting transversal pairs suffice, with no diversity cap

**Theorem.** For unmarked four-sets the sharp lower bound 27 holds if each class admits three distinct, pairwise intersecting transversal pairs. A transversal pair meets every member. The three pairs either form a triangle, giving a subfamily of a triple majority, or share a center, in which case every exception contains the three leaves. The latter condition allows an arbitrary subfamily of extensions of that triple. The number of exceptions may grow with the order.

In particular any unmarked improvement, enlarged to maximal intersecting families, needs a class with at most two transversal pairs. Indeed maximality forces every extension of a transversal pair, and disjoint pairs would have disjoint extensions. We do not require that arbitrary enlargement preserve a chosen triple of pairs.

Strip star-contained families and their centers. A restricted majority losing one of its points becomes star-contained. A centered family losing a leaf loses all its exceptions. Stop at eight points with the usual 35 bound. Write $n$ for the remaining order. The checker for this section is `python3 common.py`.

### High orders and single exceptions

A centered family with one exception has four forced pair stars available for the count: draw the center joined to all four points of the exception. Only the exception avoids all drawn edges. For two or more exceptions draw just the three pairs to the common triple. At most $n-4$ members avoid these edges. Indeed a regular member avoiding the leaves must hit each distinct fourth point of an exception. For two exceptions there are at most $n-6$ such regular members, for three at most one, and for more none. Draw the triangle for a majority.

With $r$ single-exception classes we thus have at most $3(n-7)+r$ edges. A strict improvement implies at most $26+(n-4)(n-7-r)+r$ independent four-sets. The affine price test rules this out at orders 19 through 36. From 37 on the Hilton–Milner capacity bound suffices, checked by forward differences. At orders 15 through 18 the same price test forces at least $2,5,8,11$ single-exception classes respectively. Designate exactly that many as special, writing $r$ henceforth for this designated number, zero below 15. Extra single-exception classes can use the ordinary common-triple rule.

### Seven core points

Retain the previous notation for centers and core. Here all centers are distinct and there are no majorities. Each ordinary class gets one fixed exception triple. Let $u$ count ordinary classes whose triple lies in the core. These can supply at most $u$ distinct labels. All other classes with a one-center exception are called suppliers. A special supplier has just one such exception. An ordinary supplier has its fixed triple through another center, so has no core exception and its $b$ labels contain the same core pair. Thus $1\le b\le5$. These suppliers have no core exceptions in either case.

For $b=1,2,3,4,5$ the supplier forbids at least $f=4,7,9,10,10$ triples at its own center. Count triples on the five points outside the common pair missing at least one of the $b$ chosen points. At most $u$ prohibitions per supplier can be paid by the ordinary core labels. The remaining supplier exceptions can save at most one miss each. Precisely, start with the complementary witnesses for the $35-u$ triples outside the ordinary core labels as in the eight-exception proof, temporarily ignoring supplier exceptions. None of the singleton witnesses uses a supplier center since no supplier takes a core exception. Thus we can add the supplier prohibitions separately and obtain at least
$$35-u-\sum_{\rm suppliers}\bigl(b-\max(0,f-u)\bigr)$$
misses.

Here $u\le6$ except when all seven classes are ordinary core classes, already settled by the label bound. Each summand is at most one, and is nonpositive for $u\le3$. Thus up to eight centers the bound suffices. With ten or eleven centers the special count gives $u\le2$. With nine centers only $u=4$ and five special suppliers could fail. In that case all four ordinary labels must fill prohibitions at each supplier or we recover the missing unit. Hence all five supplier labels have the same four disjoint triples, so are identical by taking the complement of their union. There are at most five labels in total, a contradiction.

### One full majority on eight core points

Use the earlier 30 core sets and 30 triples of types $1M+3F$ and $1M+2F$. All centers are good. First suppose $n\le15$. Count only the singleton sets through the $q=n-8-r$ ordinary centers. There are at most six such centers. Allow each special class one exception for the entire calculation, including the two-center sets used below.

For each ordinary class count its core and counted singleton exceptions, minus its forbidden counted triples. A positive profit needs a singleton exception, since core exceptions alone force at least as many prohibitions by the two-to-two incidence count. Its triple $T$ forces six prohibitions. If the fixed exception triple contains another center, there are no core exceptions and at most four counted singleton exceptions (extend a fixed pair to type $1M+2F$). Thus in a profitable class the fixed triple is $T$ itself. There are at most three core extensions and $q-1$ singleton extensions. Profit is at most $q-4$, and at least seven extensions force all members to meet $T$.

Each profitable pair forces a two-center hole as before. An ordinary class with a counted two-center exception has at least nine prohibitions. If its fixed triple contains one center it can take at most four counted singleton exceptions and at most $q-2$ counted two-center exceptions. With two centers in the fixed triple it can take at most seven two-center exceptions and no singleton or core exception. Thus these classes cannot profit even counting the extra layer. The bound is
$$30-r-(q-4)g+\binom g2\ge27$$
for $r=0,q\le6$ or $r=2,q=5$.

At orders 16 through 18 there are at most three ordinary centers. Restore all singleton sets. Let $L$ consist of the labels supplied by ordinary classes with a core exception triple and at least one counted singleton exception. Write $\ell=|L|\le3$. Ignore all singleton prohibitions with labels in $L$, and correspondingly give no credit for covering those singleton sets. Each source class of $L$ takes at most three counted core sets and still has at least $6-\ell$ prohibitions.

Other classes with counted singleton exceptions have no core exceptions. With just one singleton exception they still have at least $6-\ell$ prohibitions. With two or more they use distinct triples since their fixed triple contains a particular other center. Two different products of prohibitions have union of size at least nine. Thus at most four singleton exceptions cost at least $9-\ell$ prohibitions. Finally the classes with no counted singleton exceptions can collectively gain at most $\ell$: take the distinct core sets they cover. The union of their forbidden triples before deleting $L$ has size at least the number of these sets by the two-to-two count. After deleting $L$ at most $\ell$ is lost. This gives at least 27 misses.

### All remaining traces

Use $j$ majorities and $h=n-7-j$ centered classes. On $m$ core points an ordinary class takes at most $m-3$ core sets, a special class at most one. Apply the affine price at budget $3j$ against the threshold $27+(m-3)(h-r)+r$. Generate surviving partial triangle traces as before, charging each missing vertex one edge. For each remaining trace try every allowed count of bad centers and every split into special and ordinary classes. The checker may choose $d=0,1,2$ separately in each case. Take independent core four-sets $I$ and independent core triples $J$ meeting the union of the traces in at least $d$ points. Count $I$ and all extensions of $J$ by one good center.

Here are the exact bounds in the routine **score**. Bad classes can only contribute exceptions. For an ordinary class whose fixed triple $T$ lies in the core, allow every extension in $I$ and, if $T\in J$, one per good center other than its own. For a triple through one other center, allow all extensions of its core pair into $J$ at that center. More centers give zero. For good classes subtract the number of triples in $J$ disjoint from the core part of the fixed triple whenever every regular counted member must meet that part. This holds if any fourth extension point is another center or if there are at least four extensions, since a counted regular member has just three core points. Otherwise **small** tries every selection of up to three counted exceptions and subtracts the union of their disjoint neighborhoods in $J$; ignoring uncounted exceptions only helps the class. A good special class can gain one only if a possible exception has no disjoint partner in $J$. A bad special class costs at most one.

The checker takes the largest allowed net contribution per class type. The 25 surviving choices of trace and counts after the preliminary tests all leave at least 27 misses. This completes the common-triple theorem.


## One majority, two unrestricted families, and a second equality pattern

On ten points suppose just one of the three families is contained in a triple majority. **At least 27 sets are missed, and the missed sets at equality have exactly two types up to permutation.** This argument uses no diversity or transversal hypothesis on either remaining class.

Fill the majority on $M$ and choose one of the two remaining colors at each covered set outside it. Partition those 140 sets into 35 blocks indexed by triples $T$ of the other seven points $U$. Each block contains the three copies $T+x$ for $x\in M$ and the fourth set $U\setminus T$.

Call a color dominant at $T$ if it occurs on at least two copies. A disjoint triple cannot use this color on even one copy, because one of the two indices differs from its own. Thus the dominant red and blue triples form disjoint intersecting families $A,B$ on seven points. Write $Z$ for the remaining triples, and $N$ for disjointness neighborhood. A block in $Z$ covers at most two sets. If both colors appear on copies then the fourth set can take neither, and otherwise at most one copy is colored. A block in $Z$ with neighbors of both dominant colors cannot color any copy. Hence the losses are at least
$$2|Z|+|Z\cap N(A)\cap N(B)|.$$

Run `python3 dominant.py`. The minimum is 27. Here is the finite argument. The checker enumerates maximal cliques in the intersection graph of the 35 triples by pivoting. A maximal extension must use the pivot or a nonneighbor of it, and previously visited branches are retained as exclusions. There are 6127 maximal families and 15 orbits under all permutations of seven points. Enlarge $A,B$ independently, permitting overlap, and fix the first enlargement up to permutation. It suffices to try unions of size at least 22, since fourteen nondominant blocks already cost 28. Allocate each overlap element to either side and then delete every possible subset retaining union size at least 22. This includes every original disjoint pair.

At equality both families have size 13, all nine remaining triples have neighbors of both colors, and the checker verifies the following alternatives. In each case the two supports are disjoint.

* Both families consist of triples taking at least two points of a fixed triple.
* One is a majority on $Q$. The other consists of a triple $P$ and all triples through the remaining point $s$ meeting $P$.

These descriptions also give constructions. Color all three copies of each dominant triple accordingly. Give its complementary four-set the opposite color. For nondominant triples color the complementary four-set arbitrarily. Four-sets on seven points meet one another, and each meets every copy except those in its own block. Dominant families are intersecting, so the assignments work. Equality forces every dominant block full and only the three copies missed in every other block. Enlarging the initial majority could not have added any coverage at equality.

The first pattern misses the usual sets through a spare point and one from each of three triples. The second misses precisely the sets with one point of $M$, **two of $P$**, and one of $Q$. There are again $3^3=27$. No point belongs to every miss in this second pattern. In particular a proof that assumes a common spare point at equality would exclude a genuine optimizer. Adding full stars extends both examples to higher orders.

## Search for a strict improvement

Compile [seek27.cpp](seek27.cpp) with `g++ -O3 -std=c++17 seek27.cpp -o seek27` and keep assertions enabled. The following are heuristic runs. Each insertion removes conflicting memberships of the chosen color, then tries to refill newly short sets from the other colors. A temperature schedule permits temporary losses. The search imposes no condition on transversal pairs, centers or diversity. The best state of each run is rechecked by direct disjointness tests and a fresh positive-part sum.

| Invocation | Initial state and scope | Runs | Best loss observed |
|---|---|---:|---:|
| `./seek27` | Empty, orders 9–14 with zero, one or two distinct unit marks | 144 | 30 |
| `./seek27 all` | Empty, every integer partition of every mass through the [order bounds](radius-core.md#residue-three) | 88 | 30 |
| `./seek27 all warm` | Same profiles, disjoint majorities plus stars | 88 | 27 |

The last run starts at 27 for orders at least ten and 33 at nine. No run found a strict improvement. In particular even the best empty-start runs missed the known optimum of the restricted problem. These experiments give no lower bound.
