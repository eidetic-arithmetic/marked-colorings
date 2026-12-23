/-
The alternative for one spare name above an integer line.
-/
import FracDenom.MedianExcess
import FracDenom.MedianWing

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}

theorem Board.flat (h : Board c s t G F) (ι : Wing s ↪ α) (v : V)
    (h₀ : ∀ H : Finset α, H.card = s-1 → ¬ On c t F v H) : Flat (restrict F ι v) := by
  constructor
  · intro T ht
    obtain ⟨w,e⟩ := h.frames.next v
    obtain ⟨R,g,hw⟩ := h.gaps e ι
    have hz : (Tᶜ).card = s := by rw [card_compl,ZMod.card,ht]; omega
    let Z : Spot s := ⟨Tᶜ,hz⟩
    refine ⟨R \ restrict F ι w Z,?_⟩
    intro X hx
    have hd : edges X Z := by
      exact Finset.disjoint_left.mpr fun _ h₁ h₂ => mem_compl.mp h₂ (hx h₁)
    exact ⟨_,hw.fresh hd,hw.extend hd⟩
  intro T ht
  let H := T.map ι
  have hh : H.card = s-1 := by unfold H;rw [card_map];omega
  obtain ⟨A,ha,hu⟩ := (h.tests v hh).quiet (h₀ H hh)
  obtain ⟨B,hb,-,he⟩ := exists_subsuperset_card_eq (subset_univ A) ha
    (by rw [card_univ,h.output]; have := Nat.mul_le_mul_right t h.three;omega)
  refine ⟨B,?_⟩
  intro X hx
  have hs : H ⊆ X.val.map ι := Finset.map_subset_map.mpr hx
  obtain ⟨x,hy,hw⟩ := fits_of_subset hs (by rw [hh,card_map,X.property,Nat.sub_add_cancel h.pos])
  apply fits_of_subset
  · unfold restrict
    rw [← hw]
    exact (hu x (mem_compl.mpr hy)).trans hb
  rw [h.restrict_size,he]

theorem Board.remove (h : Board c s t G F) (h₀ : ∀ v (H : Finset α), H.card = s-1 → ¬ On c t F v H) :
    Nonempty (Fold G Ω t) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Wing s) ≤ Fintype.card α by
    rw [ZMod.card]; have := h.long; omega)
  exact round h.pos (restrict F ι) (h.restrict_size ι) (fun v => h.flat ι v (h₀ v))
    h.frames.next (fun _ _ e => h.gaps e ι)

theorem Board.alternative (h : Board c s t G F) (hc : G.Connected) :
    Nonempty (Fold G Ω t) ∨ s ≤ t ∧ Fintype.card α = c*s+1 ∧ HasFold G (t-s) (c*(t-s)) := by
  by_cases he : ∃ v, ∃ H : Finset α, H.card = s-1 ∧ On c t F v H
  · obtain ⟨v,H,hh,hv⟩ := he
    obtain ⟨r,hr⟩ := h.copy hc (h.all_on hc hh hv)
    exact Or.inr (h.factor hr v)
  push Not at he
  exact Or.inl (h.remove he)

end FracDenom.Median
