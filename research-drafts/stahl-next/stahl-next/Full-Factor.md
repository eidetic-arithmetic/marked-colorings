# A full layer even with inactive exchanges

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A component that has a crossing

Under the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy),
take a connected component $J$ of active misses under exchanges.
Write $P_i(C)$ for the exterior classes, $M_x(C)$ for **all**
missed replacements of $x\in C$, and
$$
               L_x(C)=\{t:C-x+t\text{ is active}\}.
$$
An exchange in $L_x$ is called a swap. Call a list of either
kind partial if it is a nonempty proper subset of its class.
Say $J$ has a crossing if some $M_x(C)$ in it misses a
transversal. Equivalently, $M_x(C)$ is partial or empty, by
the second active condition. This is exactly a crossing to
another active miss in the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).

**Theorem.** If $J$ has a crossing, at most two colors in $J$
have partial $L$ lists. If no $M$ list there is partial, at
most one color has partial $L$ lists. In particular $J$ has
at least one full layer factor in the first case and two in
the second. A factor may have just one member.

Specifically, let $S_i=\bigcup_{C\in J} P_i(C)$,
$s_i=|P_i(C)|$, $b_i=|S_i|-s_i$. The $S_i$ are disjoint and
$s_i$ are constant. For any color with no partial $L$ list,
all $\binom{b_i+s_i}{b_i}$ choices for $C\cap S_i$ occur,
independently of the other factors. All sites counted by
these factors are **active**, not just missed.

## Two inactive directions cannot flank a crossing

At a fixed $C$ suppose there is a transversal $T$ avoiding
$M_z$ and meeting $M_x\setminus L_x$ and
$M_y\setminus L_y$ in different colors. For
$B=U\setminus(C\cup T)$ the extension $B+z$ is active while
$B+x,B+y$ are inactive. The
[rainbow four-set lemma](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
makes the two colors equal, a contradiction.

Suppose some $M_z$ is partial, of color $i$. All partial
$M$ lists throughout $J$ then have color $i$ by the
[partial list theorem](Partial-Lists.md#one-color-for-all-partial-lists).
If the other two colors $j,k$ both have partial $L$ lists,
realize these simultaneously with the partial $M_z$ at a
single member, as follows.

* From the member with $M_z$ partial, take a path of swaps
  to a member with a partial $L$ list of color $j$. Reorder
  the swaps with color $j$ first. After that initial segment
  the partial $M_z$ persists by
  [propagation](Partial-Lists.md#propagation-across-other-colors),
  and the partial $L$ list persists backwards from the other
  end by commutation of swaps.
* Starting there, repeat with color $k$. Both partial lists
  persist through these initial swaps of color $k$.

Now the partial $L$ lists of colors $j,k$ lie in full $M$
lists. Choose $T$ avoiding $M_z$ and meeting each of those
full lists outside its $L$ list. This is impossible by the
preceding argument.

If no $M$ list is partial, an empty $M_z$ must occur since
$J$ has a crossing. It stays empty after every swap $y\to t$.
Indeed $y\ne z$, and every transversal including $t$ leads
to an active $B+z$ by the three-way rule. Such a transversal
becomes one including $y$ at the new member, with $B$ unchanged.
Its new list at $z$ thus misses a transversal, so is empty
by hypothesis. Now any two distinct colors with partial $L$
lists give the same contradiction as above, retaining the
empty $M_z$ throughout.

## The product

For clarity the [swap product](Monochrome-Swaps.md#products-of-swap-components)
applies to $L$ here. A swap in color $i$ preserves all exterior
classes except for one replacement inside $P_i$. It preserves
the entire list of available swaps of each other color by
[commutation and reversal](Partial-Lists.md#propagation-across-other-colors).
Reordering paths by color therefore realizes the exterior
parts independently. In particular their supports $S_i$ are
disjoint, and all points off the supports belong to every
member.

If a color $i$ has no partial $L$ list, each point in
$C\cap S_i$ can be swapped to all of $P_i(C)$. Indeed if it
had no swap, consider a first step on a path where it acquires
a swap. This step must be a swap $y\to t$ of color $i$, by
commutation. The new list is full, so the point can be replaced
by $y$ there. But the result also replaces it by $t$ at the
preceding member, a contradiction. Permanent absence of swaps
would keep the point in every member, contrary to membership
in $S_i$. This proves the asserted full layer.
