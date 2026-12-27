# Almost transversal pairs in the costly class

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

At order sixteen take [one repair per deficient four-set](Lower-Nine.md#choosing-a-single-repair)
and a class of size $f\le799$ needing at least
$d\ge\lceil(1187-f)/25\rceil$ deletions for intersection, where
$d$ denotes the actual minimum. Suppose every chosen repair in
this class has five extensions. **Every pair is missed by at
least three members of the class.**

Indeed if a pair $x,y$ is missed by at most two members, every
record meets that pair. A record missing both would have at
least three extensions missing both. The
[one-pair proof](Upper-25-Tradeoff.md#using-the-witnesses)
uses just this throughout its matching and shadow estimates on
the two parts containing exactly one of $x,y$. Count at most
$\binom{14}3=364$ members containing both, then restore at most
two missing both.

Starting at $d\ge16$ this gives $f\le730$, hence $d\ge19$.
Repeating at $19,22,25,26$ gives respectively the bounds
$646,562,548,478$ on $f$, each forcing at least the next value
of $d$ or contradicting [the lower bound 547](Exterior-Links.md#a-lower-bound-from-all-projections).
Use the [tradeoff calculation](upper25_tradeoff.py) with
$366+\mathrm{bound}(16,1,d)$ for the entries.
