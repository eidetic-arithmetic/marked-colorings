/-
A common injection on the whole input alphabet.
-/
import FracDenom.MedianTravel

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}
variable {r : α → Ω}

theorem Board.hit (h : Board c s t G F) (u : Copy s F r)
    (v : V) (hx : X.card = s) (ha : x ∈ X) : r x ∈ F v X := by
  have hk : (X.erase x).card = s-1 := by rw [card_erase_of_mem ha,hx]
  have he : 1 < ((X.erase x)ᶜ).card := by have := h.room hk; have := h.three; omega
  have hm := (show Label _ _ _ _ from u v _ hk x (notMem_erase x X)).mem he
  rwa [row,insert_erase ha] at hm

theorem avoidance (hs : 0 < s) (ht : 3*s+1 ≤ Fintype.card α)
    (hx : X.card ≤ s) (ha : x ∉ X) :
    ∃ Y : Finset α, Y.card = s ∧ x ∈ Y ∧ Disjoint X Y := by
  obtain ⟨Y,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq
    (show ({x} : Finset α) ⊆ Xᶜ from singleton_subset_iff.mpr (mem_compl.mpr ha))
    (show ({x} : Finset α).card ≤ s by rw [card_singleton]; exact hs)
    (by rw [card_compl]; omega)
  exact ⟨Y,h₃,h₁ (mem_singleton_self _),disjoint_right.mpr fun _ hu => mem_compl.mp (h₂ hu)⟩

theorem Board.uses (h : Board c s t G F) (u : Copy s F r)
    (v : V) (hx : X.card = s) (x : α) : r x ∈ F v X ↔ x ∈ X := by
  refine ⟨fun he => ?_,h.hit u v hx⟩
  by_contra hn
  obtain ⟨w,e⟩ := h.frames.next v
  obtain ⟨Y,hy,ha,hd⟩ := avoidance h.pos h.long hx.le hn
  exact disjoint_left.mp (h.separate e hx hy hd) he (h.hit u w hy ha)

theorem Board.inj (h : Board c s t G F) (u : Copy s F r) (v : V) : Function.Injective r := by
  intro x y he
  by_contra hn
  obtain ⟨Y,hy,ha,hd⟩ := avoidance h.pos h.long
    (show ({y} : Finset α).card ≤ s by rw [card_singleton]; exact h.pos) (by simpa using hn)
  have hm := h.hit u v hy ha
  rw [he,h.uses u v hy] at hm
  exact disjoint_left.mp hd (mem_singleton_self _) hm

omit [Fintype Ω] in
theorem Copy.near_core (u : Copy s F r)
    (v : V) (hh : H.card = s-1) (hx : x ∉ H) (hy : y ∉ H) (hn : y ≠ x)
    (ha : a ∉ univ.image r) (he : a ∈ row F v H x) : a ∈ row F v H y := by
  by_contra hb
  have hm := mem_sdiff.mpr ⟨he,hb⟩
  rw [u v H hh x hx y (mem_compl.mpr hy) hn,mem_singleton] at hm
  exact ha (mem_image.mpr ⟨x,mem_univ _,hm.symm⟩)

end FracDenom.Median
