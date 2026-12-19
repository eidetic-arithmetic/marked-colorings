/-
Every disjoint pair on a factor has a circular parametrization.
With any slack, one exchange can be made at position zero alone.
-/
import FracDenom.ProductSwap

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p k s t : ℕ} [NeZero p]
    (h : Ratio p k) {A B : Finset Ω} {x y : Ω}
include h

theorem separated : (circle p k).Adj 0 ↑k := by
  simpa using jump h 0 (le_refl k) (show k+k ≤ p by have := h.room; omega)

theorem paired (hn : p*s ≤ k*Fintype.card Ω)
    (ha : A.card = s) (hb : B.card = s) (hd : Disjoint A B) :
    PairSets (circle p k) 0 ↑k s A B := by
  obtain ⟨f,he⟩ := ((circle_fold h s).pad ((rounded h.den).mpr hn)).prescribe rfl 0 ha
  apply (PairSets.iff ha hb).mpr
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]
  exact ⟨_,_,_,f,rfl,fun _ => f.joint_zero.mpr (f.separate (separated h))⟩

theorem loose (hs : 0 < s) (hn : p*s < k*Fintype.card Ω) (e : Change x y A B)
    (ha : A.card = s) (hb : B.card = s) :
    ∃ f d : Fold (circle p k) Ω s, f.colors 0 = A ∧ d.colors 0 = B ∧
      ∀ i : ZMod p, i ≠ 0 → f.colors i = d.colors i := by
  have hc : PairSets (Duplicate.net p k) (Duplicate.start p) (Duplicate.stop p) s A B := by
    obtain ⟨A',_,ha',_,_⟩ := Distant.two_sets (s := s) (Ω := Fin (extra p k s))
      (by rw [Fintype.card_fin]; exact (double_le h s).trans (by simp [extra]))
    obtain ⟨C,hC,hc⟩ := target_of_size (z := (A ∩ B).card) A' ha'
      (by rw [Fintype.card_fin]; exact (double_le h s).trans (by simp [extra]))
      ((card_le_card inter_subset_left).trans_eq ha)
    have hcl : Switch.Close A' C 1 := by
      have h₁ := card_sdiff_add_card_inter A' C
      have h₂ := card_sdiff_add_card_inter A B
      have hu := e.close
      unfold Switch.Close at *
      rw [ha',hc] at h₁
      rw [ha] at h₂
      omega
    have hi := (PairSets.iff ha' hC).mp (Duplicate.move h hs _ (Fintype.card_fin _) A' C ha' hC hcl)
    rw [hc,Fintype.card_fin] at hi
    exact (PairSets.iff ha hb).mpr (hi.pad ((Distant.extra_iff h).mpr hn))
  obtain ⟨f,ha,hb⟩ := hc
  let r (i : ZMod p) := if i = 0 then Duplicate.stop p else Sum.inl i
  have hr (i) : Twins.collapse 0 1 (r i) = i := by by_cases he : i = 0 <;> simp [r,Twins.collapse,Duplicate.stop,he]
  have hd : ∀ ⦃i j⦄, (circle p k).Adj i j → (Duplicate.net p k).Adj (r i) (r j) := by
    intro i j hu
    change (circle p k).Adj (Twins.collapse 0 1 (r i)) (Twins.collapse 0 1 (r j))
    rwa [hr,hr]
  refine ⟨f.pull Sum.inl (fun _ _ e => e),f.pull r hd,ha,?_,?_⟩
  · change f.colors (r 0) = _
    simpa [r] using hb
  · intro i hi
    change f.colors (Sum.inl i) = f.colors (r i)
    simp [r,hi]

omit h in
theorem full (f : Fold (circle p k) Ω (k*t)) (hn : Fintype.card Ω = p*t)
    (h : Ratio p k) (o : Ω) : (f.cls o).card = k := by
  have he := sum_eq_sum_iff_of_le (s := univ) (fun o _ => indep_bound h (f.indep o))
  exact he.mp (by rw [hits]; simp [hn]; ring) _ (mem_univ o)

end FracDenom.Palettes
