/-
Either of two disjoint edges is invisible at all folds. Together
they cost exactly one extra name at one odd fold.
-/
import FracDenom.SoloPrice
import FracDenom.SoloCompare

open SimpleGraph
namespace FracDenom.Solo.Edits

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {x y u v : V} {q d g : ℕ} (h : Edits G H x y u v q d g)

include h

theorem alone (s : ℕ) : foldPrice (G ⊔ edge x y) s = foldPrice G s := by
  have hl : foldPrice G s ≤ foldPrice (G ⊔ edge x y) s := by
    obtain ⟨Ω,i,e,⟨f⟩⟩ := foldPrice.has (G ⊔ edge x y) s
    exact HasFold.bound ⟨_,i,e,⟨f.pull id (fun _ _ a => Or.inl a)⟩⟩
  refine hl.antisymm' (foldPrice.le.mpr ((pairCount.join_iff h.first.distinct).mp ?_))
  rw [(h.prices s).1,value]
  split
  · exact (h.counts s 0).1.mpr ⟨Nat.zero_le _,‹_›⟩
  · exact (unrestricted h.odd h.first s).spare s (by omega) le_rfl _ (Nat.zero_le _)

theorem square (s : ℕ) :
    foldPrice G s = value q s ∧
    foldPrice (G ⊔ edge u v) s = foldPrice G s ∧
    foldPrice (G ⊔ edge x y) s = foldPrice G s ∧
    foldPrice (G ⊔ edge u v ⊔ edge x y) s = foldPrice G s + if s = q then 1 else 0 := by
  rw [← h.change]
  obtain ⟨h₁,h₂,h₃⟩ := h.prices s
  exact ⟨h₁,h₂.trans h₁.symm,h.alone s,by rwa [h₁]⟩

theorem fourth (hq : 1 < q) :
    fracChromaticNumber (G ⊔ edge x y) = 3 ∧ FirstFold (G ⊔ edge x y) 2 := by
  have := h.odd
  apply starts _ (h.first.lower.trans (fracChromaticNumber_mono le_sup_left))
  · rw [h.alone,(h.prices 1).1,value,ite_eq_right (by omega)]
  · rw [h.alone,(h.prices 2).1,value,ite_eq_left (by omega)]

theorem bound : q ≤ atomBound (Fintype.card V) := by
  apply price_cutoff (G := H) (H := H ⊔ edge x y) x
  · rw [(h.prices q).2.2,(h.prices q).2.1,ite_eq_left rfl]
    omega
  · intro s _ hs
    rw [(h.prices s).2.2,(h.prices s).2.1,ite_eq_right hs.ne,add_zero]

end FracDenom.Solo.Edits
