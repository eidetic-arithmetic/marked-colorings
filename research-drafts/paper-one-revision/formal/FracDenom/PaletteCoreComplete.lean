/-
Transfer a recovered group to the known letters and finish by induction.
-/
import FracDenom.PaletteCoreOpposite

open Finset
namespace FracDenom.PaletteCore

open Triples TripleLoad FourPairs SixRoutes
open EdgeGrid (pairs between in_pair second)
open Doubling (Groups)
open scoped Classical
variable {V Ω : Type} {U W T S H Z e f g l : Finset V}
variable {J Q : Finset (Finset V)} {a b x y z w : V} {k : ℕ}
variable {F F' : Finset V → Finset Ω} {P B : V → Finset Ω} {D R N M : Finset Ω} {o : Ω}
variable {L : Ω → Finset (Finset V)} {d : V → ℕ}
variable [Fintype Ω]


theorem Reserve.add (p : Reserve W k F U J D S P) (l : ((W \ U) \ S).card ≤ 2)
    (q : Linked J) (i : x ∈ (W \ U) \ S) :
    ∃ B, Reserve W k F U J D (insert x S) B := by
  obtain ⟨N,a,b,c⟩ := p.choose l q i
  obtain ⟨m,n⟩ := mem_sdiff.mp i
  have v : Disjoint N (D ∪ S.biUnion P) :=
    disjoint_left.mpr fun _ k' => (mem_sdiff.mp (a k')).2
  obtain ⟨B,g,t,u⟩ := p.groups.add n b (Disjoint.mono_right subset_union_right v)
  refine ⟨B,p.toSheet,insert_subset m p.sub,g,disjoint_left.mpr ?_,?_⟩
  · intro o j h
    obtain ⟨y,r,s⟩ := mem_biUnion.mp h
    rcases mem_insert.mp r with rfl|w
    · rw [t] at s
      exact disjoint_left.mp v s (mem_union_left _ j)
    rw [u _ w] at s
    exact disjoint_left.mp p.clean j (mem_biUnion.mpr ⟨y,w,s⟩)
  intro z w e j y h d
  rcases mem_insert.mp h with rfl|r
  · obtain ⟨f,r,s⟩ := p.route.next j
    rw [t]
    exact Disjoint.mono_right (c f r) (p.apart j r s w m d)
  rw [u _ r]
  exact p.avoid w j r d

theorem Reserve.complete (p : Reserve W k F U J D S P) (l : ((W \ U) \ S).card ≤ 2)
    (q : Linked J) : ∃ B, Reserve W k F U J D (W \ U) B := by
  suffices h : ∀ n : ℕ, ∀ S P, Reserve W k F U J D S P → ((W \ U) \ S).card ≤ n →
      n ≤ 2 → ∃ B, Reserve W k F U J D (W \ U) B from h 2 S P p l le_rfl
  intro n
  induction n with
  | zero =>
    intro T B r a _
    have h := Subset.antisymm r.sub (sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero a)))
    exact ⟨_,h ▸ r⟩
  | succ n ih =>
    intro T B r a b
    by_cases u : W \ U ⊆ T
    · exact ⟨_,(Subset.antisymm r.sub u) ▸ r⟩
    obtain ⟨x,m,v⟩ := not_subset.mp u
    obtain ⟨C,c⟩ := r.add (a.trans b) q (mem_sdiff.mpr ⟨m,v⟩)
    refine ih _ _ c ?_ (by omega)
    have := card_sdiff_add_card_eq_card r.sub
    have w := card_sdiff_add_card_eq_card c.sub
    rw [card_insert_of_notMem v] at w
    omega

theorem Partial.complete (p : Partial W k F U J D H P) :
    ∃ B, Reserve W k F U J D (W \ U) B := by
  rcases p.missing with ⟨l,rfl|q⟩
  · exact ⟨P,p.initial⟩
  exact p.initial.complete l q

end FracDenom.PaletteCore
