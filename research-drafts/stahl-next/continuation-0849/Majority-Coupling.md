# A positive density of exceptions outside all odd majorities

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra developed the two-scale coupling argument.

Use the notation and assignment of roles in [Two deleted points for majorities of any size](Majority-Pairs.md). In width two, each name may be assigned to **any** majority containing its support, of size $2r+1$ with $1\le r\le k-1$, at no charge. Each other name has a designated center and pays for its occurrences away from that center.

**Theorem.** There is an absolute $c>0$ such that in every saving the total charge $D$ is at least
$$
                              c\binom{2k+2}{k} .
$$
The marks and the number of labels are unrestricted. The statement concerns every assignment, so one may minimize each charge separately.

The proof uses the two smallest majority sizes among those with many unmarked points. If the sizes are comparable, two names can be forced to miss a complementary split by the earlier pair test. If the sizes are far apart, both names can be made to change together while all other names are unlikely to change in the opposite direction.

## Consequences of the pair test

Suppose on the contrary that $\epsilon=2D/\binom{2k}k\to0$ along a sequence. The earlier finite bound gives $k\to\infty$. Write $u_i=e_i-$ the number of names assigned to center $i$, $J=\{i:u_i\ne0\}$, $Z=N\setminus J$, and let $A$ be the number of majority names. For each such name put
$$
       q_c=|T_c\cap Z|,\qquad a_c=\min\{r_c,k-r_c+1\}.
$$
Call a name large on $Z$ when $q_c\ge r_c$.

By the arguments for (4) of the pair test there are at least three names large on $Z$, and
$$
                 W=\sum_c p_{r_c}|T_c\cap J|\le 3A/2 .             \tag{7}
$$
The only case needing adjustment is $A=2$. In this case one mark is $-1$ and every other mark is zero. Treat the negative mark as an additional full star and replace it by a zero mark. Thus $Z=N$ in this case, and the full star will serve as the first of the three names. Give it index zero. Both other names are large on the old zero set as well. Their indices tend to infinity, by the pair test with the negative point. All pair tests involving those two regular names below use the original zero set.

Let $L$ be the number of names large on $Z$, including that extra star when present. List the positive indices of these names in increasing order, with the extra zero first when present. Denote the full list by $r_1,\ldots,r_L$. For two positive indices $r\le t$ in the list, the proof of (6) with the more accurate variance bound gives
$$
     \epsilon(1/r+1/t)\ge\frac1{\sqrt{(6a_r+1)(6a_t+1)}} ,          \tag{8}
$$
where $a_r=\min(r,k-r+1)$, and similarly for $t$. Indeed in the simultaneous test the even subset used for the first majority has size $2r$ or $2r-2$. Its complement in the remaining $2k$ points has size at most $2(k-r+1)$. Use the smaller of the two, and do the same for the other majority. There are at least $r,t$ original zero points to select from respectively, including in the adjusted case.

In particular $r/t\le196\epsilon^2$ and $a_t\ge r/(196\epsilon^2)$ for any such pair. Therefore $r_2\to\infty$, $r_1=o(r_2)$, $r_2=o(r_3)$ and $L=O(\log r_L)$. Also $|Z|\ge r_L$. These estimates hold with the extra zero because the other two indices then go to infinity.

## The other names have small total effect on unmarked points

For every majority not large on $Z$ we have
$$
      p_{r_c}|T_c\cap J|-3/2\ge (r_c+2)p_{r_c}-3/2\ge0 .
$$
The final bound follows from the estimate for $p_r$ in the pair test. For $r_c\ge3$ the right side is at least $c_0\sqrt{r_c}$ for some absolute $c_0>0$, since it is positive at $3$, $4$ and for $r>4$ by $p_r\ge1/(2\sqrt r)$. For $r_c=1$ the name has $q_c=0$. For $r_c=2$ there is at most one name of this kind with $q_c>0$, since two could both be hit by a pair of zero points and would violate (5) for small $\epsilon$. By (7) the total of the left sides over names not large on $Z$ is at most $3L/2$. In particular
$$
          \sum_{c\text{ not large on } Z}\frac{q_c}{\sqrt{a_c}}=O(L).         \tag{9}
$$
Indeed each summand of positive numerator with $r_c\ge3$ has $r_c=O(L^2)=o(k)$, hence $a_c=r_c$.

The large names after the second satisfy
$$
                       \sum_{j=3}^L\frac1{\sqrt{a_{r_j}}}
                                        =o(1/\sqrt{r_2}).        \tag{10}
$$
Except possibly for the last, the indices are at most $k/2$ and grow by factors tending uniformly to infinity. Sum the geometric bound beginning at $r_3$. For the last term use (8) with $r_2$.

## A nearly Boolean function on middle sets

Enlarge each majority to its full predicate $g_c(S)=[|T_c\cap S|> |T_c|/2]$, on sets of all sizes, with the same convention for the possible extra star. Define
$$
                    f(S)=\sum_c g_c(S)-u(S)-1 .
$$
The sum here and below runs only over these predicates. On the $k$-layer every negative value requires a charged exception at that site. Hence for a uniform site the probability of a negative value tends to zero. For a uniform middle set $X$ of size $k+1$ the same is true. Indeed with probability tending to one $|X\cap Z|\ge |Z|/3$, by hypergeometric variance and $|Z|\to\infty$. If $f(X)<0$ then all deletions of a zero point still have negative value. Count such incidences, using the upper bound $|Z|$ on extensions of each site. Since $f(X)+f(\bar X)=1$ exactly, we get
$$
                           \Pr[f(X)\in\{0,1\}]\longrightarrow1 .              \tag{11}
$$

## Coupling two uniform middle sets

Write $T_1,T_2$ for the two selected majority sets, with the extra singleton first if present. Partition $Z$ into
$$
  B_1=T_1\cap Z,\quad B_2=(T_2\setminus T_1)\cap Z,\quad
  B_0=Z\setminus(B_1\cup B_2).
$$
Here $|B_2|\asymp r_2$ and $|B_0|\sim |Z|$. Choose the same uniform middle-set trace on $J$ for two sets $X^-,X^+$. This means sampling with the trace distribution induced by the full middle layer. On $Z$, independently draw their two vectors of block counts from the conditional multivariate hypergeometric law. In each block use the same uniform ordering to realize the two selections by initial segments, independently across blocks. Both marginal middle sets are uniform.

With probability bounded away from zero the following hold simultaneously.

* Both counts in $B_1,B_2$ increase from minus to plus.
* Both selected predicates change from zero to one.
* At most $C\sqrt{r_2}$ elements are removed from $B_0$, for an absolute constant $C$.

Here are details of the probability assertion. In the common trace, the number to be selected in $Z$ differs from $|Z|/2$ by $O(\sqrt{|Z|})$ with probability as close to one as desired by choosing the constant large. For each $T_i$ of unbounded index, its count on $J$ differs from half of $|T_i\cap J|$ by $O(\sqrt{r_i})$ with the same convention. We may pass to a subsequence on which the first index tends to infinity or stays fixed. If it stays fixed, require a prescribed pattern on $T_1\cap J$ of size nearest half, with the tie chosen to permit both outputs by varying $B_1$. Such a pattern exists because $|B_1|\ge1$. Its probability is bounded below, and the constants in the other tests can be chosen to retain a positive probability.

When $|B_1|$ grows, take minus and plus counts respectively below and above half of $|B_1|$ by between $C_1\sqrt{|B_1|}$ and $(C_1+1)\sqrt{|B_1|}$, choosing $C_1$ large enough to cross the first threshold. For bounded $|B_1|$ take the empty and full selections, with positive probability. In the common ordering of $B_1$ the two counts on $T_2\cap B_1$ then differ from half its size by $o(\sqrt{r_2})$ in probability. This follows from the conditional hypergeometric variances $O(|B_1|)$ and the count windows just chosen. In $B_2$ use analogous windows with a sufficiently large fixed $C_2$ to cross the second threshold.

Each required growing-block window has probability bounded below conditionally on the preceding choices. In fact one draws a block of size $b\to\infty$, $b=o(M)$ from $M$ positions with $M/2+O(\sqrt M)$ selected. The mass at every integer in a fixed $O(\sqrt b)$ window around $b/2$ is bounded below by a constant times $1/\sqrt b$. This follows at once by applying Stirling's formula to the two central binomial coefficients for the block and its complement divided by the central coefficient for all positions, with the stated deviations. Exposing $B_1$ leaves the same hypothesis for $B_2$. This proves the three claims.

## Little can be lost in the compensating deletion

On the event just constructed the only removals are in $B_0$. For a bound on losses consider, whether or not the event occurs, the last $d=\lceil C\sqrt{r_2}\rceil$ selected points in the ordering of $B_0$ for $X^-$. With probability tending to one $|X^-\cap B_0|\ge |B_0|/3$. Conditional on $X^-$ the $d$ removals are uniform without replacement. We do **not** further condition this estimate on the event.

For a majority $c$ write $b_c=|B_0\cap T_c|$. On the indicated size range the number of removed points of $T_c$ is stochastically dominated by a binomial with $d$ trials and success probability $\min(1,4b_c/|B_0|)$, by sequential exposure. Under the uniform middle law each value of $|X^-\cap T_c|$ has probability $O(1/\sqrt{a_c})$, by the central hypergeometric formula or Stirling's bounds on the two binomial factors. For loss from an initial count $r_c+l$, $l\ge1$, at least $l$ deletions of that majority are necessary. Summing the binomial tails over $l$ gives the bound
$$
             O\left(\frac{d}{\sqrt{a_c}}\min(1,b_c/|B_0|)\right)
$$
on the probability of that loss and the indicated size range together. By (9) the sum for names not large on $Z$ is $O(\sqrt{r_2}L/|Z|)=o(1)$. By (10) the sum for large names after the second is also $o(1)$.

Thus with positive probability both selected predicates increase, every other predicate is nondecreasing, and (11) holds at **both** coupled sets. The marks agree there because the trace on $J$ is unchanged. This would give $f(X^+)\ge f(X^-)+2$, a contradiction.

## A name with exponentially many exceptions

In particular any width-two saving must have a name contained in no odd majority whose diversity is $\exp(\Omega(k))$. Indeed if the number $d$ of exceptions at a best center is at most $\binom{k+1+l}{k+1}$, the Kruskal–Katona estimate in the pair test charges at least $k(k+1)/((l+1)(l+2))-1$ in star deficit per exception. Take $l=\lfloor \delta k\rfloor$ with a sufficiently small fixed positive $\delta$. If all names outside the majorities had this diversity bound, the total deficit budget of less than half the layer would contradict the theorem.
