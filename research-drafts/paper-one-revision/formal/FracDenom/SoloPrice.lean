/-
Three consecutive graphs. The first edit never changes a price.
The second changes just the first admissible odd price.
-/
import FracDenom.SoloLists

open Finset SimpleGraph
namespace FracDenom.Solo
open Guard (Runs)

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {x y u v : V} {s q d g : ℕ} {c : Bool}

def value (q s : ℕ) : ℕ := if s%2 = 0 ∨ q ≤ s then 3*s else 3*s+1

theorem price (ho : q%2 = 1) (h : Runs G x y (Table q c) 1 d g) (s : ℕ) :
    foldPrice G s = value q s := by
  classical
  have he : (∃ z, Table q c s z) ↔ s%2 = 0 ∨ q ≤ s := by
    refine ⟨fun ⟨_,hz⟩ => hz.2.1,fun e => ⟨s,le_rfl,e,?_⟩⟩
    omega
  have ht : ∃ z, Table q c 2 z := ⟨2,even_entry ho rfl le_rfl⟩
  rw [(unrestricted ho h 2).prices (by decide) le_rfl ht,value]
  simp only [he]

theorem closed (ho : q%2 = 1) (h : Runs H x y (Table q true) 1 d g) (s : ℕ) :
    foldPrice (H ⊔ edge x y) s = value q s + if s = q then 1 else 0 := by
  have he : (foldPrice (H ⊔ edge x y) s ≤ 3*s) ↔ Table q true s 0 :=
    foldPrice.le.trans ((pairCount.join_iff h.distinct).symm.trans (h.tight s 0))
  have hl : foldPrice H s ≤ foldPrice (H ⊔ edge x y) s := by
    obtain ⟨Ω,i,e,⟨f⟩⟩ := foldPrice.has (H ⊔ edge x y) s
    exact HasFold.bound ⟨_,i,e,⟨f.pull id (fun _ _ a => Or.inl a)⟩⟩
  rw [price ho h] at hl
  by_cases ht : Table q true s 0
  · have := he.mpr ht
    have hn : s ≠ q := fun hq => (Nat.lt_irrefl _) (ht.2.2 rfl hq)
    rw [value,ite_eq_left ht.2.1] at hl ⊢
    rw [ite_eq_right hn,add_zero]
    exact this.antisymm hl
  · have hs : 0 < s := Nat.pos_of_ne_zero fun e => ht (e.symm ▸ even_entry ho rfl le_rfl)
    rw [(unrestricted ho h s).one hs le_rfl ht]
    simp only [Table,value] at ht ⊢
    split_ifs <;> omega

theorem starts (G : SimpleGraph V) (h : 3 ≤ fracChromaticNumber G)
    (ha : foldPrice G 1 = 4) (hb : foldPrice G 2 = 6) :
    fracChromaticNumber G = 3 ∧ FirstFold G 2 := by
  have hf : fracChromaticNumber G = 3 := by
    have hl := foldPrice.lower G 2
    rw [hb] at hl
    norm_num at hl
    linarith
  refine ⟨hf,by decide,foldPrice.tight_iff.mpr ?_,fun s hs ht => ?_⟩
  · rw [hb,hf]
    norm_num
  · by_contra! e
    obtain rfl : s = 1 := by omega
    rw [foldPrice.tight_iff,ha,hf] at ht
    norm_num at ht

namespace Edits

variable (h : Edits G H x y u v q d g)
include h

theorem prices (s : ℕ) :
    foldPrice G s = value q s ∧ foldPrice H s = value q s ∧
    foldPrice (H ⊔ edge x y) s = value q s + if s = q then 1 else 0 :=
  ⟨price h.odd h.first s,price h.odd h.second s,closed h.odd h.second s⟩

theorem early (hq : 1 < q) :
    (fracChromaticNumber G = 3 ∧ FirstFold G 2) ∧
    (fracChromaticNumber H = 3 ∧ FirstFold H 2) ∧
    (fracChromaticNumber (H ⊔ edge x y) = 3 ∧ FirstFold (H ⊔ edge x y) 2) := by
  have := h.odd
  have hv := h.prices 1
  have hw := h.prices 2
  have h₁ : value q 1 = 4 := by rw [value,ite_eq_right (by omega)]
  have h₂ : value q 2 = 6 := by rw [value,ite_eq_left (by omega)]
  rw [h₁,ite_eq_right (by omega),add_zero] at hv
  rw [h₂,ite_eq_right (by omega),add_zero] at hw
  exact ⟨starts _ h.first.lower hv.1 hw.1,starts _ h.second.lower hv.2.1 hw.2.1,
    starts _ (h.second.lower.trans (fracChromaticNumber_mono le_sup_left)) hv.2.2 hw.2.2⟩

end Edits
end FracDenom.Solo
