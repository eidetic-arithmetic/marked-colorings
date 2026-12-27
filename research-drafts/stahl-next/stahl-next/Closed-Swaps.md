# Removing closed systems of swaps and crossings

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sharp bound without active privacy

Partially color five-sets on twelve points, using three colors
with different colors on disjoint sets. Assume each six-set
contains a colored site. At a miss $C$, label an exterior pair
by the color on the other five exterior points, leaving it blank
if they are missed. Call $C$ active when some triangle of labels
is rainbow. Impose two conditions **only at active misses**.

1. Each $C+t$ has just one color $a_C(t)$ on its colored facets.
   If $a_C(i)\ne a_C(j)$ the exterior pair $ij$ is labeled.
2. For each $x\in C$, the points $t$ for which $C-x+t$ is missed
   have at most one color $a_C(t)$.

**If the inactive misses are pairwise intersecting, there are
at least 90 misses.** The same holds if each inactive miss sees
all three edge labels and is disjoint from at most one other
**inactive** miss. Neither version restricts the number of active
partners of any miss. There is no private-face assumption.
The [six-point design and two triples](Monochrome-Swaps.md#the-theorem)
give equality even without any private face.

The first condition holds automatically wherever all disjoint
partners are absent, by the same reference. It also holds on the
[closed systems of private transitions](Winding-Deletion.md#the-bound-on-the-remaining-misses)
by comparison with the reverse witnesses. We also describe how to handle private and nonprivate components
separately.

## The local obstruction to closure

At a blank pair $ij$ call a common labeled neighbor $q$ a
rainbow witness if the three vertex colors taken from
$C+i,C+j,C+q$ are distinct. Use the
following condition, allowing the colors to be chosen for the
particular witnesses.

> At two disjoint inactive misses with unused pair $ij$, there
> is no choice of rainbow witnesses at both ends.

It holds vacuously for intersecting inactive misses. In the
other case suppose $D$ has just one disjoint inactive partner
with unused pair $ij$. On every other blank pair $uv$ the
two incident label sets $L_u,L_v$ at $D$ are equal singletons.
Indeed they are the palettes on the two six-sets extending
the active opposite miss, and condition 1 applies to its blank
pair $uv$.

Suppose $q$ is a rainbow witness at $ij$, with vertex colors
$1,2,3$ at $i,j,q$ in order. Then $iq,jq$ have labels $2,1$,
so $L_q$ is double and all edges at $q$ are labeled. Both $i,k$
and $j,k$ are labeled for every other $k$. Indeed if $ik$ is
blank then $L_i=L_k=\{2\}$, and $jk$ cannot be labeled since
$L_j$ avoids 2. Nor can it be blank since $L_j$ contains 1.
The same argument applies interchanging $i,j$.
Every such $k$ must have vertex color 3. Otherwise the complete
triangle with $q$ and one of $i,j$ has three vertex colors,
forcing three edge labels. Now label 3 has nowhere to occur,
contrary to hypothesis. Thus the two stated cases both give
the required local obstruction. They also give **zero matching
winding cost** at every inactive miss, since a blank pair with
equal singleton incident labels cannot have a rainbow witness
and a labeled pair with one would give an active miss.

## A cycle of actual transitions

For each active $C$ let $T=\{t_1,t_2,t_3\}$ represent the three
exterior colors, with $a_C(t_i)=i$, and put
$B=U\setminus(C\cup T)$. All three $B+t_i$ are colored $i$ by
condition 1 and disjointness. Call $(C,B)$ a state.

For $x\in C$ put $A=C-x$. An extension $A+t_i$ is either missed
or colored $i$. If $B+x$ has color $i$, then $A+t_i$ must be
missed and is active by the witnesses at $B$, replacing $t_i$
by $x$. The other two $A+t_j$ are colored by condition 2.
This gives a swap. If $B+x$ is missed we claim all three
$A+t_i$ are colored. Otherwise, say $E=A+t_i$ is missed.
The other two $A+t_j,A+t_k$ are colored $j,k$. Both $D=B+x$
and $E$ are inactive. Indeed their pair $t_jt_k$ is blank and
their corresponding six-sets show $j,k$ respectively, by
the witnesses at $B$ and $A$. This contradicts condition 1
if either is active. But $t_i$ at $D$ and $x$ at $E$ are
rainbow witnesses at that blank pair. At $D$ use the three
colors supplied by $B+t_h$, and at $E$ use $A+t_j,A+t_k$
and the color $i$ on $E+x=C+t_i$. This contradicts the
local obstruction. Thus all three extensions are colored,
and $B+x$ is active with the same representatives. This
gives a crossing.

Take the signed faces $(C,B),(B,C)$ over all states.
The [two-completion argument](Monochrome-Swaps.md#an-odd-walk-before-assuming-monochromatic-swaps)
now works unchanged. A deletion on the small side gives the
two choices in a repeated color. A deletion on the large side
gives either the swap just proved or the crossing just proved.
For instance over $A,B$ in a swap, all four extensions of
$B$ to the remaining points are colored, with one label repeated.
Omitting either occurrence of this label gives the two large-side
completions. At a crossing both sides have three colored extensions
and the one missed extension by $x$. Consequently each component
under these moves is a signed cycle over $\mathbb F_2$.

## Using the parity

If the alternating count from positive is odd then some signed
component contains a state and its reverse. Indeed separate
components exchanged by reversal give even total count by the
[word identity](rainbow-pairs.md#signed-faces-and-alternating-words)
summed on one of the cycles. A path to the reverse gives an odd
number of crossings.

The [swap product argument](Monochrome-Swaps.md#products-of-swap-components)
through [the balanced layers](Monochrome-Swaps.md#closing-the-balanced-layers)
therefore gives at least 90 misses. To spell out its applicability,
the input at every active miss is an exterior partition into
three nonempty parts, a colored triple at $B$ for every transversal,
and for each $x$ exactly the swap or crossing rule above.
Every missed swap to $A+t_i$ is realized for every transversal
containing $t_i$, since $B+x$ must then be colored $i$.
This also supplies the reverse inclusions when varying a
representative. The product proof uses these moves and condition
2 to commute different colors and identify the full layer
factors. In the subsequent layer count the rule on a neighboring
site and its complement follows from the same choice between
a swap and a crossing. No comparison of arbitrary missed sites
is needed in these steps.

Otherwise the cycle has even alternating count. Use the
[erasure construction](Winding-Deletion.md#erasing-the-private-transitions)
with rows $K_{C,D}=[a_C(i)\ne a_C(j)]$ on **all active misses**
and zero at other rows. The signed chain of $KP^{\mathsf T}$
and its reversal is exactly the cycle just proved, since the
coefficient on $(C,B)$ counts unequal pairs in its remaining
triple. Hence $K+K^{\mathsf T}$ is even and in the matrix kernel.
It cancels all edges between active misses and colored sites
by the same split calculation, using any colored facet of
each $C+i$. Apply [the matching bound](Matching-Winding.md#repair-at-an-omitted-pair)
to the remaining graph. Since all inactive prices are zero
under either hypothesis, this gives $21|M|\ge 693b_6/8$.
This completes the proof.

## Variants

* The local obstruction alone suffices in the cycle argument.
  If it holds, the [weighted row estimate](Winding-Rows.md#seven-disjoint-partners)
  applies in place of zero inactive prices. Its transfer needs
  only the monochromatic six-sets at active misses. Thus, for
  example, it suffices for each inactive miss to have at most
  seven disjoint partners and to see all three edge labels.
* A closed private collection of active misses can be treated
  separately by the original private erasure. In this version
  require condition 2 only on the remaining active misses,
  and require every swap and crossing from their states to
  stay among them. The private collection satisfies condition 1.
  Thus the obstruction argument still excludes a missed
  extension on both sides of a crossing, and the two signed
  cycles can be treated separately. In particular no closure
  assumption beyond these local rules concerns inactive rows.
