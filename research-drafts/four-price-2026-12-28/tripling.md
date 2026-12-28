# Reading three consecutive prices

Three consecutive prices can be transferred at bounded degree. The argument after [doubling](doubling.md) uses the graph of all pairs that meet a color class. Put $t=3k-2$ and $N=9k-4=3t+2$ for $k\ge1$. A coloring below assigns $t$ names to each triple on nine letters from a set $\Omega$ of $N$ names, with disjoint lists on disjoint triples. This is an extremal budget by the one-factor [whole block theorem](whole.md). The aim is to extract an exact $k$-fold coloring from a construction at this budget.

## The two tests

Choose six letters $U$, a letter $z$ outside them, and a set $R$ of $3k$ names. Let $D=\Omega\setminus R$. The following tests are on some collection of pairs $Q$ in $U$ whose disjointness graph is connected and has an odd cycle.

1. On the four letters $U\setminus A$ at least $4k-2$ different members of $D$ occur, for each $A\in Q$.
2. The list on $A\cup\{z\}$ contains the same $k$ names of $R$ for every $A\in Q$.

We only need the existence of this choice after the coloring is given.

Here is the reduction with a common central copy of $KG(9,3)$. Let $Y$ be connected with at least one edge, and suppose each edge lies in a triangle. One fresh vertex per edge achieves this without changing feasibility on at least $3k$ names at fold $k$. Fix a root $o$. For every $U,z$ as above, add the categorical product of $Y$ with the disjointness graph of pairs in $U$, identifying $(o,A)$ with $A\cup\{z\}$ at the center. Join $(x,A)$ to all central triples in $U\setminus A$.

An input coloring on $3k+d$ names at fold $k$ gives a coloring at fold $3k$ on $9k+d$ names. At the center take unions from nine groups of $k$ names. On the product use the two groups in $A$ and the list at $x$, transferring the input coloring to the palette outside the six groups and taking the root list to the group at $z$. Two-name descent gives the other two upper bounds.

Conversely suppose the tests always succeed. At budget $N$ each entry $(x,A)$ of the chosen product for $A\in Q$ takes at least $k$ names in $R$, by the first test. At the root these restrictions contain a common $k$-set by the second. Suppose the same is true at $x$, and let $xyz$ be a triangle in $Y$. At $y,z$ the restrictions avoid the common set at $x$ because every pair in $Q$ has a disjoint partner. Along each edge of $Q$ the opposite restrictions at $y,z$ are complementary in the remaining $2k$ names. Connectedness and an odd cycle make each row constant. This gives a common $k$-set at the next vertex, hence everywhere. Adjacent common sets are disjoint, giving a $k$-fold coloring of $Y$ on $3k$ names. Descent gives the implications at the other two budgets as well.

To keep bounded degree, put a central copy at every vertex of $Y$ and join disjoint triples across each edge. Join $(x,A)$ only to the local triples in $U\setminus A$. A test that persists in copies cross-disjoint against the original one can be propagated along $Y$, provided it retains the same persistence property. The order and maximum degree increase by at most constant factors.

## A tight six-letter set

Charge every name with a common letter to one such letter. This includes unused names, with a free choice of letter. Denote the numbers charged by $p_i$. Call a letter low if $p_i<k$.

**Lemma.** If at most six letters are low then the tests succeed.

Indeed take any three letters with at least $k$ charges each. Their names cannot occur on the six remaining letters $U$. Two complementary triples in $U$ require $2t=6k-4$ names, so the three charges are exactly $k$ apiece. Let $R$ be their groups. Every complementary pair of triples in $U$ partitions $D$.

For each pair $A$ in $U$ let $I_A$ be the intersection of the lists on triples of $U$ containing $A$. The union on the four letters outside $A$ is $D\setminus I_A$. Call $A$ bad if $|I_A|\ge2k-1$. For a good pair the first test holds, and $A\cup\{z\}$ can use only $I_A$ and the group at $z$. Hence it uses all of the latter group, for any one fixed $z$ outside $U$.

There is no path of three bad pairs on four distinct letters. For consecutive pairs the union of their intersections lies in one list of size $3k-2$. Thus at most $k-1$ names in the middle intersection lie outside the first, and likewise for the last. The end intersections are disjoint by taking complementary triples containing the end pairs. This leaves at most $2k-2$ names in the middle, a contradiction.

Every connected component of the bad graph is therefore a star or a triangle, allowing isolated vertices. The complement has a perfect matching except possibly when one vertex is bad with every other vertex. To see this take a maximum good matching. If it leaves at least four unmatched vertices, all their pairs are bad, impossible. For two unmatched vertices $x,y$, the pair $xy$ is bad. If its component is a triangle, some matched edge avoids that triangle and can be replaced by two edges to $x,y$. For a star take $y$ to be a leaf. If $x$ has a good neighbor, match it to $x$ and its former partner to $y$. In the only remaining case all pairs on the other five vertices are good. Their disjointness graph contains a five-cycle, for example $12,34,15,23,45$. Taking the matching or this cycle gives $Q$.

## Reduction to a covering problem

Seven or more low letters leave a small covering problem. For a low letter write $e_i=k-1-p_i$. Every low triple $E$ needs at least $1+\sum_{i\in E}e_i$ names uncharged to letters. Each such name has an intersecting support with no common letter. On $w$ low letters the restriction still has size at most $3w-8$ by the bound below. If the restriction has a common letter, intersecting a global witness off that letter gives the bound directly. With $h=\sum e_i$ and $b$ the total of the charges above $k$, this gives
$$
 \binom w3+\binom{w-1}2 h \le (3w-8)(w-4+h-b).
$$
It leaves $b=0$ and $h\le2,1,1$ for $w=7,8,9$ respectively. We will use a matching in these cases. It is important to control the lists actually forced on the triples, since enlarging supports can change the available witnesses.

## How to repeat the tests at bounded degree

In the six-letter proof let $J$ be all good pairs, except that if there is a bad triangle, take just the pairs running between that triangle and the other three letters. They are all good because there is no bad path of length three. In both cases $J$ contains a matching or a five-cycle as before. Every member of $J$ has a disjoint partner in $J$. Call a triple active if it contains a member of $J$. Within $U$ the complement of an active triple is active, either because there is no bad triangle or because the active triples meet both sides of a split into threes.

Retain only the following information.

* Active triples inside $U$ partition $D$ in complementary pairs.
* For $A\in J$ at most $2k-2$ names of $D$ are absent on the triples inside $U\setminus A$.
* For $A\in J$ and $j$ outside $U$, the list on $A\cup\{j\}$ contains the full group at $j$. These three groups partition $R$ into $k$-sets.

In any cross-disjoint copy, each active triple inside $U$ must keep its entire list. Its complement excludes the rest of $D$. A pair of $J$ in the complement, taken with each outside letter, excludes all of $R$. For $A\cup\{j\}$ the second condition leaves room for at most $2k-2$ names of $D$. A disjoint partner for $A$ taken with either other outside letter excludes the two other groups. So the full group at $j$ persists too. This proves all three conditions in the new copy.

## How one full group suffices

Suppose $U$ is split into two triples and $J$ consists of the nine pairs crossing the split. Assume the first two conditions and that one group of $k$ names in $R$ is charged to a letter $z$ outside $U$. The third condition follows. In fact extend any $A\in J$ to a perfect matching in $J$. Append the three outside letters in any order. The three lists on the resulting triples each use at least $k$ names of $R$, so together partition $R$ there. All $k$ names charged to $z$ must be on the triple using $z$. For the two other outside letters the opposite restrictions along disjoint pairs in $J$ are complementary in the remaining $2k$ names. The disjointness graph of $J$ is connected and contains a triangle. This proves constancy and gives the other groups.

It therefore suffices, when $7\le w\le8$, to find the split within the low letters. Enlarge the uncharged supports on these letters to maximal intersecting families with no common letter. If a restriction has a common letter, first add a triple avoiding that letter and meeting every member. Take a global witness avoiding it and complete its low part within the low letters. For a restriction with several common letters one can first extend it to the family of all triples containing a fixed common pair and then add witnesses off either endpoint meeting each other. An empty restriction can be enlarged freely.

Write $e(S)=\sum_{i\in S}e_i$. A sufficient test in this finite covering problem is the following.

1. Each active triple $E$ in $U$ has exactly $1+e(E)$ enlarged supports covering it. In all, $2+e(U)$ such supports meet the collection of active triples.
2. At most $e(A)$ enlarged supports contain every triple of $U$ through $A$, for each crossing pair $A$.

Take $D$ to consist of the charged groups on $U$ and the $2+e(U)$ names from the first test. This gives exactly $6k-4$ names. All the available names on an active triple are forced by equality. Two complementary lists exhaust $D$. The second test says that the intersection on triples through $A$ has at most $2k-2$ names, as required. It remains to establish this test and exclude $w=9$.

## Intersecting triples

In fact there is a structural proof. First take a maximal intersecting family of triples without a common letter on $w\ge7$ letters. A pair meeting every member is called a transversal. By maximality all triples through a transversal are present.

* With no transversal there are at most ten members.
* Otherwise choose a transversal $uv$. Besides the $w-2$ triples through it, there are two nonempty cross-intersecting families $P,Q$ of pairs on the other letters, used with $u,v$ respectively. Each consists of every pair meeting the entire other family.
* If one side is a singleton, this gives a center $a$ and a triple $T$ off it. The family consists of $T$ and all triples through $a$ meeting $T$. If one side is a star with at least three edges, both are the full star at the same point. This gives all triples meeting a fixed triple in at least two letters. These are the two top types, of size $3w-8$. Each has three transversals, a star or triangle respectively. The letter degrees are $3\bmod(w-4)$ in either type.
* A side with just two adjacent edges gives the full star on the other side together with the pair of leaves. The family has size $2w-2$ with two transversals, and the degrees are $2w-4,w,w,4,4$ followed by $w-5$ twos.
* In the remaining case neither side has a common letter. They are two copies of a triangle or one contains two disjoint pairs, putting the other in the four crossing pairs. In the latter case the other also contains two disjoint pairs, since it has no common letter and cannot contain a triangle. All four crossing pairs force the opposite side to consist of just the two original pairs. Thus $|P|+|Q|\le6$, giving at most $w+4$ members, with just one transversal. When $w=7$ and equality holds, the two degrees at $u,v$ are $7,9$ or $8,8$. The other five degrees sum to 17, are at most five, and include a one since the pairs use at most four letters. In particular at most three degrees are divisible by three.

For the first assertion, each pair occurs at most three times by a witness missing both endpoints. If no pair repeats, a vertex has degree at most three by a witness avoiding it. Counting through any one triple then gives at most seven members. Otherwise take a pair $uv$ of maximum multiplicity $d=2,3$. The triples off both endpoints contain all $d$ third letters, so there are at most $4-d$ such triples (use maximal multiplicity when $d=2$). Again form $P,Q$ at just one endpoint, both nonempty or there is a transversal. For $d=2$ each side has maximum degree two. A singleton on one side allows at most four pairs on the other, and two adjacent pairs allow at most three. For $d=3$ neither side can have a common letter in the unique triple off the endpoints. A star with center outside this triple would have to use leaves in the triple. Its center with the other endpoint would miss the triple, but the opposite side must still meet every star edge and meet that triple. For three leaves this forces the opposite side to use only the same three star edges. For two leaves there are only the two star edges and the pair of leaves. A singleton would give a common letter in the triple. Together with the two nonstar case above this proves $|P|+|Q|\le6$ in all cases, giving ten.

## A count of open paths

First take $h=0$, so $w-4$ families cover all triples. Draw the graph of all transversal pairs, giving each edge to one family for which it is a transversal. Write $r$ for its number of edges, $B=\sum_v\binom{d_v}2$ for its number of adjacent edge pairs, and $O$ for the number of these with nonadjacent ends. If $I$ counts independent triples then counting the edges in each triple gives
$$
          3I=3\binom w3-3r(w-2)+2B+O .
$$
A family given $j=0,1,2$ edges covers at most $10,6,3$ independent triples respectively. With three edges it covers none except possibly the leaf triple of a star. If the leaves are independent the three paths through the center are open and belong to this family alone. Thus
$$
         3 I \le 30(w-4)-10r+O .
$$
Since $\binom d2\ge 2d-3$, we have $B\ge4r-3w$. Hence
$$
        3\binom w3-30(w-4)-6w\le(3w-24)r .
$$
For nine letters this requires at least 16 edges, impossible with five families.

For eight letters all inequalities are equalities. Every degree is two or three. Every open path belongs to a three-edge star whose leaves are independent. But each leaf has another neighbor. The resulting path from the center through the leaf must be closed, since its two edges cannot belong to the same three-edge star. This contradicts independence of the leaves, since all neighbors of the center are leaves. Thus there are no open paths. The components are cliques of order three or four, necessarily two fours. The twelve edges use all four families to capacity, hence each four splits into a triangle and the star at the remaining letter. Take the two triangles as the split of $U$. A mixed triple belongs precisely to the majority family on the side it meets twice. The tests follow.

## Seven letters with ordinary demand

Some maximal family has top size 13. Otherwise the sizes are $12,12,12$ or $12,12,11$. In the first case each degree 2 in a size-12 family contributes residue 2 modulo three and all its other degrees have residue 1. A letter with two twos would have total degree at most 14, below 15. Thus the six twos occur on six different letters, requiring an excess incidence at each when there are only three. In the second case the two sets of twos are again disjoint. At their four letters the size-11 family must have degree divisible by three, which is impossible by the degree description.

If a top family is majority on $T$, consider triples made from one letter of $T$ and two of the remaining four. For each pair in the four, all these triples must use the same one of the two remaining families. Indeed opposite pairs with different third letters give disjoint triples, so the three choices on either side have one common value and those values are opposite. Thus the pairs in the four divide into a star and a triangle $S$. On $T\cup S$ a triple using two from $S$ and one from $T$ uses only the triangle's family. One with two from $T$ and one from $S$ uses only the top family. It misses a pair from each side of the division in the four, either of which can be taken with the unused letter of $T$ to exclude the corresponding family.

Otherwise choose a top family with center $a$ and exceptional triple $T$, and write $S$ for the other three letters. The mixed triples on $T,S$ must use exactly one of the other two families, by complementarity. For a fixed $s\in S$ the triples with $s$ and two from $T$ have a common value $c_s$, since $\{a\}\cup(S\setminus\{s\})$ must use the opposite value. Also each triple with one from $T$ and $S\setminus\{s\}$ has that opposite value. If $c_s$ differs from the two other values, its family has a common letter $s$. Indeed a member avoiding $s$ must have at least two letters of $T$, and meeting every triple of the form $\{s,t,p\}$ with $t\in T$ and $p\in S\setminus\{s\}$ forces it to be $T$. This misses a triple using $a,s$ and a second letter of $S$ in the same family. Therefore the values are constant. Again a mixed triple has just one value determined by the side containing two of its letters.

## Extra demand

If $w=9$ and $h=1$, all six families are top since the total slack is two. Each letter except the distinguished one needs 35 incidences. Between 35 and 37 there is no number congruent to $6\cdot3$ modulo five.

If $w=8$ and $h=1$, the slack is three so at least four of five families are top. With all five top each ordinary letter needs 27 incidences and can have at most 30, hence has precisely 27 by the residue modulo four. The nine excess incidences cannot all go on one letter. With one family of size 14, at most one excess triple remains. At least one of its degree-two letters is ordinary, but neither 27 nor 28 has residue 2 modulo four.

At seven letters with $h=2$ all five families are top and the slack is zero. A letter with no extra demand would need $15+2\cdot5=25$ incidences, impossible modulo three.

At seven with $h=1$ let $x$ be the extra letter. Four families must cover each triple through $x$ twice and each other triple once. The slack below the maximum 52 is two. A single size-12 family among three top families would give residue 1 at five letters, impossible since each ordinary letter needs 20 or 21. Two size-12 families leave zero slack, so at each of the six ordinary letters both would have to give residue 1, also impossible. With one size-11 family its degree one gives the wrong residue at any letter, including $x$.

Thus all four are top. The degree at $x$ is 30 and each other degree is 21, by reduction modulo three. The two singly required triples covered twice are disjoint triples $P,Q$ partitioning the six ordinary letters. Each takes two families. All triples in $P\cup\{x\}$ use both $P$ families since they miss $Q$, and likewise on the other side. Hence a $P$ family can use only triples meeting its four in at least two letters. On triples with two letters of this four and one from $Q$, the two $P$ families must give exactly one value between them. This includes the pairs using $x$ because a triple with $x$ and one letter from either side needs two values, and on each side opposite pairs with different outside letters cannot share a value. More explicitly, the $P$ pairs avoiding $x$ require one value on every choice in $Q$. For each opposite pair using $x$ this leaves room for at most one $P$ value on each choice. Similarly at most one $Q$ value is available there, so both must be used. The opposite-pair argument again gives a star and a triangle on each four.

If both stars are centered at $x$, omit $x$ and split along $P,Q$. Otherwise let the first center $y$ be different from $x$. Omit $y$ and split along the triangle $(P\cup\{x\})\setminus\{y\}$ and $Q$. On mixed triples the three values available are the first triangle and the two values of the second four. A pair across the split avoiding $x$ has no common value, as can be seen by completing it once on either side without $x$. For a pair $xq$ there is at most one common value, since completion in $Q$ uses only the second four and completion in the first triangle uses just one value from the second four. This proves both tests in the last case.

## Consequence

For any connected input with at least one edge the construction therefore transfers the budget $3k$ at fold $k$ simultaneously to all three budgets $9k-2r$ at folds $3k-r$, $r=0,1,2$. The palette in the central copy is already minimal there. In particular the graph with input prices $3k+\mathbf1_{k\notin M}$ gives exactly
$$
        3(3k-r)+r+\mathbf1_{k\notin M}
$$
for every nonzero additive submonoid $M$, at bounded degree. As in [doubling](doubling.md), the multiples of a fixed $q$ and the initial string of misses through $L$ have the sharp order costs $D(q)$ and $D(L)$ respectively. Just the prices at the multiples of three in the prefix suffice for the lower bound, by nondivisibility by three.

## Every alphabet from nine on

The same rule holds with $KG(n,3)$ at the center, for **every** $n\ge9$. The three output budgets are $nk-2r$ for $r=0,1,2$. In particular the slope $n/3$ need not be an integer.

Use $N=nk-4$. The low-letter inequality is unchanged. It excludes $w\ge13$ and forces $h=b=0$ for $10\le w\le12$. Indeed $\binom{w-1}2>3w-8$ from seven letters on. For $w\ge13$ the difference $\binom w3-(w-4)(3w-8)$ is positive and increasing. The open path inequality excludes $w\ge9$ at ordinary demand, since $r\le3(w-4)$ there and
$$
   3\binom w3-30(w-4)-6w > (3w-24)\,3(w-4) .
$$
The difference is exactly $3\binom{w-6}3$.

When $w\le6$ put all $n-6$ outside letters at full groups as before, leaving the same $D$. Otherwise use the same mixed split in $U$. All but at most two outside letters have full charged groups. Choose any three outside letters including every exception, leaving at most $3k$ names outside $D$ and the other groups. The matching argument for one full group applies verbatim to these three. Taking every such choice recovers the full charged group at each ordinary outside letter. For exceptional letters take a single fixed choice to read their groups. The persistence argument still excludes every other group one at a time.

In the graph take a product for every $U$, every three-element set $Z$ outside $U$ and every $z\in Z$. Also join $(x,A)$ to the central triples at $x$ disjoint from $A$ that use only letters outside $Z$. This includes the original test edges. In the upper coloring transfer the input to the three groups in $Z$ and the $d$ spare names. In the reverse implication a disjoint partner for $A$ in $J$ paired with any letter outside $U\cup Z$ excludes its entire group. This leaves precisely the same three-group argument. Every name occurs on some central triple at the smallest budget by the active complementary pairs and the full outside groups. Thus the lower bounds follow even without a separate result on Kneser prices.

The construction realizes
$$
        \chi_{3k-r}=nk-2r+\mathbf1_{k\notin M}
$$
for every $n\ge9$ and every nonzero additive submonoid $M$ at bounded degree. For periodic drops the order lower bound when $3\nmid n$ follows by sampling the folds $9s$ for $1\le s\le L/3$ in place of $3s$, since $3ns+1$ is not divisible by three.

## Removing two redundancies

There is a shorter proof of the outside groups. Suppose we know disjoint groups of $k$ names outside $D$ for all but $j$ of the $n-6$ outside letters, $0\le j\le2$. All we need of a known group at $x$ is its absence from every list on $A\cup\{y\}$ with $A\in J$ and $y\ne x$ outside $U$. If $x$ is an unknown letter, the restrictions of the lists on $A\cup\{x\}$ outside $D$ therefore lie in the remaining $jk$ names and each has size at least $k$. When $j=1$ this determines the group. When $j=2$ the letter opposite $x$ gives complementary restrictions along disjoint pairs in $J$. Thus the restrictions for $x$ have size $k$ and agree two steps apart. Since in this case $J$ is the crossing graph of the split, they are constant. Every pair has a disjoint partner, so the recovered group satisfies exactly the absence condition above. Repeat. With all groups known, the absence condition forces the group of each letter to occur in full on every selected pair with that letter.

For a smaller graph, fix just nine letters $C$ of the alphabet. For each triple $Z$ of $C$ choose one letter $z$ of $Z$. Take rows indexed by **all** pairs outside $Z$. Whatever the six letters $U$ turn out to be, some $Z$ avoids them, and its row includes all the pairs we want. At the root use extra edges to the central triples disjoint from $A\cup\{z\}$, keeping the root row separate. These edges force its full group at $z$, by exclusion of the other groups via a disjoint partner of $A$.

Use a rooted spanning tree of the connected input $Y$. At each $x$ take two rows for each $Z$. Call them the principal row and the auxiliary row. The principal rows have the edges of the categorical product with $Y$. The auxiliary row at $x$ is joined on disjoint pairs to the principal row at $x$ and, away from the root, to that at its parent. Both rows have the same local links to central triples avoiding $Z$ and disjoint from the pair. The root's extra edges apply only to its principal rows. For the upper bound the auxiliary list can always be chosen outside the two endpoint lists, since $3k$ names are available. For the lower bound the triangles along the tree suffice to propagate the common $k$-sets. The root auxiliary row can be retained in every case for uniformity.

The order factor and bound for the maximum degree are therefore
$$
 B_n=\binom n3+168\binom{n-3}2,\qquad B_n(\Delta(Y)+1)-1.
$$
There is no dependence of the order factor on the degree. In particular a singleton input is allowed. The output is connected: any two central triples have a common neighbor in the same copy since $n\ge9$, and each row entry has a neighbor there since $n-5\ge3$.

For a matching lower bound from sparse samples alone, $\chi_{6i}=2ni+1$ is odd for $2i\le L$. No $i$ in this range can attain the rate since its sixth multiple would have price divisible by six. With all $3L$ prices fixed, the first possible attaining fold is at least $3L$ by comparing each earlier ratio with the ratio at $3L$. This is sharp by the least majorant at the endpoint in [the local to global theorem](limits.md). Indeed the sequence with all the extra names has infimum $n/3$, and its permissible rational rates on a prefix of $L$ complete triples, under domination of the whole sequence, are exactly
$$
                 n/3 < \beta \le (nL+1)/(3L).
$$
