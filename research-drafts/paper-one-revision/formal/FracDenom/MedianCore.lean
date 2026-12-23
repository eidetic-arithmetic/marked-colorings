/-
The remaining colors at a vertex are independent of the chosen input.
-/
import FracDenom.MedianImage

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}
variable {r : α → Ω}

def rest (r : α → Ω) (F : V → Finset α → Finset Ω) (v : V) (X : Finset α) :=
  F v X \ univ.image r

theorem Board.rest_unique (h : Board c s t G F) (u : Copy s F r)
    (v : V) (hx : X.card = s) (hy : Y.card = s) : rest r F v X = rest r F v Y := by
  refine exchanges (fun T : Cell α s => rest r F v T.val) ?_ ⟨X,hx⟩ ⟨Y,hy⟩
  intro U W hn
  have ht : s-1 ≤ (U.val ∩ W.val).card := by
    have he := card_union_add_card_inter U.val W.val
    rw [U.property,W.property] at he
    omega
  obtain ⟨H,hh,hk⟩ := exists_subset_card_eq ht
  have hs := h.pos
  obtain ⟨x,hx,he⟩ := fits_of_subset (hh.trans inter_subset_left) (by rw [U.property,hk];omega)
  obtain ⟨y,hy,hf⟩ := fits_of_subset (hh.trans inter_subset_right) (by rw [W.property,hk];omega)
  change rest r F v U.val = rest r F v W.val
  rw [← he,← hf]
  by_cases hz : y = x
  · rw [hz]
  ext a
  simp only [rest,mem_sdiff]
  exact ⟨fun e => ⟨u.near_core v hk hx hy hz e.2 e.1,e.2⟩,
    fun e => ⟨u.near_core v hk hy hx (Ne.symm hz) e.2 e.1,e.2⟩⟩

theorem Board.rest_size (h : Board c s t G F) (u : Copy s F r)
    (v : V) (hx : X.card = s) : (rest r F v X).card + s = t := by
  have hu : F v X ∩ univ.image r = X.image r := by
    ext a
    constructor
    · intro ha
      obtain ⟨he,hb⟩ := mem_inter.mp ha
      obtain ⟨x,-,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨x,(h.uses u v hx x).mp he,rfl⟩
    intro ha
    obtain ⟨x,hm,rfl⟩ := mem_image.mp ha
    exact mem_inter.mpr ⟨h.hit u v hx hm,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  have ht := card_sdiff_add_card_inter (F v X) (univ.image r)
  rw [hu,card_image_of_injective _ (h.inj u v),hx,h.size _ _ hx] at ht
  exact ht

theorem Board.rest_apart (h : Board c s t G F) (u : Copy s F r)
    (e : G.Adj v w) (hx : X.card = s) : Disjoint (rest r F v X) (rest r F w X) := by
  obtain ⟨Y,hy,he⟩ := exists_subset_card_eq (show s ≤ (Xᶜ).card by
    rw [card_compl,hx]; have := h.long; omega)
  have hd : Disjoint X Y := disjoint_right.mpr fun _ ha => mem_compl.mp (hy ha)
  rw [h.rest_unique u w hx he]
  exact (h.separate e hx he hd).mono sdiff_subset sdiff_subset

end FracDenom.Median
