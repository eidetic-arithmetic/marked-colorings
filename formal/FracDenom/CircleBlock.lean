/-
The neighboring block is used in only one choice. From a palette P of
size 3t+d, a t-set D can avoid both the given t-set C and another t-set U.
This realizes the extra tree tests even when C and U coincide.
-/
import FracDenom.CircleTrim

open Finset
namespace FracDenom.Rings

variable {p k s t n d : ℕ} [NeZero p] {m : ZMod p → ℕ}
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] {c : Ω → ZMod p}
    {P C W U D : Finset Ω}

omit [Fintype Ω] in
theorem avoid (hP : P.card = 3*t+d) (hC : C.card = t) (hU : U.card = t) :
    ∃ D : Finset Ω, D ⊆ P ∧ D.card = t ∧ Disjoint D C ∧ Disjoint D U := by
  have hl : t ≤ (P \ (C ∪ U)).card := by
    rw [card_sdiff]
    have := (card_le_card (inter_subset_left : (C ∪ U) ∩ P ⊆ C ∪ U)).trans
      (card_union_le C U)
    omega
  obtain ⟨D,hd,hD⟩ := exists_subset_card_eq hl
  have he : Disjoint D (C ∪ U) := disjoint_left.mpr fun _ ho => (mem_sdiff.mp (hd ho)).2
  exact ⟨D,hd.trans sdiff_subset,hD,disjoint_union_right.mp he⟩

structure Block (c : Ω → ZMod p) (P C U : Finset Ω) (t : ℕ)
    (f g b : Fold (circle p k) Ω s) : Prop where
  readings : ∃ D W, Trim c P C W C t f ∧ Trim c P D C C t g ∧ Disjoint D W ∧ Disjoint D U
  left_eq : f.colors (left p k) = b.colors (left p k)
  right_eq : g.colors 2 = b.colors 0

variable (h : Ratio p k) (q : Stock m c P t d) {f g b : Fold (circle p k) Ω s}
include h q

theorem prepare (hs : t ≤ s) (r : Balanced p k s t n d m)
    (hp : C ⊆ P) (hC : C.card = t) (hU : U.card = t) :
    ∃ f g b : Fold (circle p k) Ω s, Block c P C U t f g b := by
  obtain ⟨D,hd,hD,hdc,hdu⟩ := avoid q.card hC hU
  obtain ⟨W,hw,hW,hwc,hwd⟩ := avoid q.card hC hD
  have h1 : Parts P C W t := ⟨hp,hw,hC,hW,hwc.symm⟩
  have h2 : Parts P D C t := ⟨hd,hp,hD,hC,hdc⟩
  obtain ⟨f,hf⟩ := trim h q r h1 (hC.trans_le hs)
  obtain ⟨g,hg⟩ := trim h q r h2 (hC.trans_le hs)
  have he : f.colors (left p k) ∩ f.colors 0 = f.colors (left p k) ∩ g.colors 2 :=
    (Trim.check h q hf).trans (Trim.signal_eq h q hf hg).symm
  obtain ⟨e,hl,hr⟩ := PairSets.transport (rfl : Fintype.card Ω = Fintype.card Ω)
    (f.size _) (f.size _) (f.size _) (g.size _) (congrArg Finset.card he)
  exact ⟨f,g,f.relabel e,⟨D,W,hf,hg,hwd.symm,hdu⟩,hl.symm,hr.symm⟩

theorem Block.pair {C' U' : Finset Ω} {f' g' b' : Fold (circle p k) Ω s}
    (a : Block c P C U t f g b) (a' : Block c P C' U' t f' g' b') :
    signal f g' = C ∩ C' := by
  obtain ⟨D,W,hf,-⟩ := a.readings
  obtain ⟨D',W',-,hg,-⟩ := a'.readings
  apply Subset.antisymm (hf.across h q hg)
  intro o ho
  obtain ⟨hl,hr⟩ := mem_inter.mp ho
  have h1 : o ∈ bins (paint c P C W) {0} := by rwa [q.first h hf.parts]
  have h2 : o ∈ bins (paint c P D' C') {2} := by
    rw [q.third h hg.parts]; exact mem_union_left _ hr
  rw [mem_bins,← left_inside h] at h1
  rw [mem_bins,← right_inside h] at h2
  exact mem_inter.mpr ⟨hf.keep hl (mem_inter.mp h1).1,hg.keep hr (mem_inter.mp h2).1⟩

end FracDenom.Rings
