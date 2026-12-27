# A single mark on eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

If one point $z$ is marked once, five intersecting four-families on
eleven points leave at least **27** missing memberships. Equality
holds by adding the star at $z$ to the
[unmarked construction](eleven.md#theorem).

Suppose the loss is at most 26. If any color lies in a star, fill
that star and consume the mark at its center or restrict away from
its unmarked center. Both the [unmarked eleven-point
theorem](eleven.md#theorem) and the [marked ten-point
theorem](marked-ten.md#theorem) preclude the result. Enlarge to
maximal families. Each has size at most 101.

## Selection and two stopping rules

Initially the demand vector $d$ has sum $330+120=450$. With $k$
colors left, take a color maximizing the number of its members
in the support $R$ of the remaining clipped demand. Break ties
by maximizing the number of these members avoiding $z$.
By the [residual demand rule](marked-ten.md#selecting-a-color-by-the-number-of-memberships-it-still-supplies)
the gain is at least
$$
 M=\left\lceil\frac{\sum d-26}{k}\right\rceil.
$$
For the first three steps the successive lower bounds are 85, 81
and 74, subtracting at most 101 per step. All types needed are in
the [large-family list](eleven.md#all-large-nonstars).

With two colors left, 123 or more support sites within any nine
points are already impossible by the [nine-point bound](marked-nine.md#theorem).
If $M<74$ use [two-color vertex deletion](eleven.md#finishing-with-two-unrestricted-colors)
on the remaining demand, with two adjacent copies at any remaining
double site. Here $\sum d\le172$. Otherwise select once more by the
same rule and try an arbitrary intersecting last class. The test
for the last class charges one loss at every remaining double site
and solves vertex cover on the support as [at ten](marked-ten.md#one-and-two-units).

## Bounds during placement

The following checks speed up this computation and can be used with
other selection rules as well.

* A new class must respect the earlier maxima, including the tie
  rule, on every previous support. We allow target transpositions
  fixing $z$ and each earlier family. Thus the [cell
  ordering](eleven.md#placing-two-families) preserves these tests.
  Inside a source cell enough points in the chosen or later target
  cells must remain for the rest of that source cell.
* In the current prefix call a site essential if its multiplicity
  does not exceed its original demand. Every class in this prefix
  must have essential members outside every star. Otherwise one
  can replace it by a star immediately. Dropping its other members
  leaves those sites paid even before any further colors are chosen.
* A candidate of size $s$ can spend at most $s-M$ members outside
  $R$. For two assigned labels partition sites by which labels they
  contain. Within any part with $a$ candidate members and $b$ sites
  of $R$, at least $(a-b)_+$ are spent. Sum this over the three
  parts meeting the pair. A single-label version uses just its degree.
  The code also charges every completed member outside $R$ directly.
  These bounds are compared individually to the allowance.
* When placing the penultimate class, suppose the first source point
  has $t$ exceptions and goes to $u$. Replacing this class by the
  star at $u$ can add at most $t$ losses. The last color must then
  be able to serve the new residual demand up to $26+t$ losses.
  This depends only on $d,u,t$ and is monotone in $t$. Store the
  answers at each point to reuse them for other types. The program
  omits this optional test for $t\ge25$.

## Counts and replay

[one_eleven.cpp](one_eleven.cpp) uses the shared
[eleven-point types](eleven_types.hpp), [last-color test](eleven_demand.hpp)
and [two-color test](two_colors.hpp). Run `leancap-run bash replay11.sh`
after the earlier orders in `replay27.sh`. These counts are cumulative
over types of the same first size.

| First size at least | After one | After two | Two colors left after the nine-point test |
|---|---|---|---|
| 101 | 3 | 1,495 | 898,115 |
| 92 | 12 | 8,431 | 2,314,786 |
| 89 | 16 | 10,850 | 2,745,618 |
| 86 | 21 | 14,200 | 2,888,856 |

The nine-point test discards 109,098 prefixes. The unrestricted
two-color rule handles 10,808. For the others the penultimate
selection leaves 4,173 last-color tests. All fail.
