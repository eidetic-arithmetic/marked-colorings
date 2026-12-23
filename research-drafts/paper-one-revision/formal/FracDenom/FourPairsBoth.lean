/-
Two pairs of colors on overlapping four-letter sets.
-/
import FracDenom.FourPairsConstant

open Finset
namespace FracDenom.FourPairs

open Triples OpenPaths TripleLoad
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}
variable {C D : Finset I} {o r : I} {w : V}


structure Both (W : Finset V) (M : Finset I) (F : I → Finset (Finset V))
    (d : V → ℕ) (x : V) (S T : Finset V) (C D : Finset I) : Prop
    extends Twin W M F d x S T where
  fst : C = occ M F S
  snd : D = occ M F T

theorem Both.flip (p : Both W M F d x S T C D) : Both W M F d x T S D C :=
  ⟨p.swap,p.snd,p.fst⟩

theorem Both.amount (p : Both W M F d x S T C D) (s : e ⊆ W) :
    (∑ z ∈ e, d z) = if x ∈ e then 1 else 0 := by
  by_cases g : x ∈ e
  · rw [← add_sum_erase e d g,p.single,sum_eq_zero fun _ k =>
      p.zero _ (s (mem_erase.mp k).2) (mem_erase.mp k).1]
    simp [g]
  rw [sum_eq_zero fun z k => p.zero z (s k) (by grind)]
  simp [g]

theorem Both.two (p : Both W M F d x S T C D) : C.card = 2 := by
  rw [p.fst,p.count p.left,(p.plus p.left).mpr (.inl rfl),need,p.amount (down p.left)]
  simp [p.out]

theorem Both.sub (p : Both W M F d x S T C D) : C ⊆ M := by
  rw [p.fst]; exact filter_subset ..

theorem Both.apart (p : Both W M F d x S T C D) {e f : Finset V} (g : Disjoint e f) :
    Disjoint (occ M F e) (occ M F f) := by
  refine disjoint_left.mpr fun i u v => ?_
  exact ((p.full _ (occ_iff.mp u).1).meet (occ_iff.mp u).2 (occ_iff.mp v).2).not_disjoint g

theorem Both.sep' (p : Both W M F d x S T C D) : Disjoint C D := by
  rw [p.fst,p.snd]
  exact p.apart p.sep

theorem Both.join (p : Both W M F d x S T C D) : M = C ∪ D :=
  (eq_of_subset_of_card_le (union_subset p.sub p.flip.sub)
    (by rw [card_union_of_disjoint p.sep',p.two,p.flip.two,p.four])).symm

theorem Both.exclude (p : Both W M F d x S T C D) (l : Disjoint (occ M F e) D) :
    occ M F e ⊆ C := by
  intro j k
  have h := (occ_iff.mp k).1
  rw [p.join] at h
  exact (mem_union.mp h).resolve_right (disjoint_left.mp l k)

theorem Both.within (p : Both W M F d x S T C D) (h : e ∈ tri (insert x S)) :
    occ M F e = C := by
  have g := down h
  refine eq_of_subset_of_card_le
    (p.exclude (p.snd.symm ▸ p.apart (Disjoint.mono_left g
      (disjoint_insert_left.mpr ⟨p.outside,p.sep⟩)))) ?_
  by_cases q : x ∈ e
  · have k := g.trans (insert_subset p.mark (down p.left))
    have t := p.meet (mem_powersetCard.mpr ⟨k,size h⟩)
    rw [need,p.amount k] at t
    simpa [p.two,q] using t
  have a : e ⊆ S := fun _ k => (mem_insert.mp (g k)).resolve_left (by grind)
  have b := eq_of_subset_of_card_le a (by rw [size p.left,size h])
  rw [b,← p.fst]

theorem Both.sole (p : Both W M F d x S T C D) (k : e ∈ pairs S) (g : z ∈ T) :
    occ M F (insert z e) ⊆ C := by
  have n : x ∉ e := fun h => p.out (down k h)
  have a : x ≠ z := fun w => p.outside (w.symm ▸ g)
  have r : insert x (T.erase z) ∈ tri (insert x T) := by
    have y := drop (size p.right) g
    exact tri_add (mem_powersetCard.mpr ⟨(down y).trans (subset_insert ..),size y⟩)
      (mem_insert_self ..) (by simp [p.outside])
  have b := Disjoint.mono (down k) (erase_subset z T) p.sep
  apply p.exclude
  rw [← p.flip.within r]
  exact p.apart (by simp [a,n,b])

end FracDenom.FourPairs
