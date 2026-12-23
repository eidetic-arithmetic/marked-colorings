/-
A single product detects all attempted savings through the descent budget.
-/
import FracDenom.HigherBand

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

open Blocks

theorem prefix_product {K : Type} [Fintype K] [Nonempty K] {a b : K → ℕ}
    (hc : 3 ≤ c) (ha : ∀ i, 0 < a i) (hs : PriceSeries h) (hr : Rise h)
    (he : ∀ i, h (a i) ≤ c*a i+b i) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ i, HasFold G (a i) (c*a i+b i)) ∧
      ∀ t d, d ≤ c-2 → HasFold G t (c*t+d) → h t ≤ c*t+d := by
  classical
  let x := Classical.arbitrary K
  have : Nonempty (Slots a) := ⟨⟨x,⟨0,ha x⟩⟩⟩
  let G := Blocks.test (Fin c) (key a) (key b)
  refine ⟨_,Fintype.ofFinite _,G,?_,?_⟩
  · intro i
    have k := offered (I:=Fin c) (key a) (key b) i
    rw [owner_count,Fintype.card_fin,key_count,key_count] at k
    exact k
  intro t d hd w
  rcases hd.eq_or_lt with rfl|u
  · have w' : HasFold G t (Fintype.card (Fin c)*t+(Fintype.card (Fin c)-2)) := by
      rwa [Fintype.card_fin]
    have k := Whole.extract (key_onto ha) (by rwa [Fintype.card_fin]) w'
    have y : Fits a b t (c-2) ∨ Fits a b (t+1) 0 := by
      simpa only [Fits,Fintype.card_fin,key_count] using k
    rcases y with z|z
    · exact below hs he z
    have v := (hr t).trans (below hs he z)
    rw [mul_add,mul_one] at v
    omega
  have w' : HasFold G t (Fintype.card (Fin c)*t+d) := by rwa [Fintype.card_fin]
  have k := Blocks.extract (key_onto ha) (by rw [Fintype.card_fin]; omega) w'
  exact below hs he (by simpa only [Fits,key_count] using k)

theorem realize_lower (hc : 3 ≤ c) (hs : PriceSeries h) (hl : Floor c h) (hr : Rise h)
    (hb : 0 < B) (hd : Determined h B) :
    ∃ u, Price u ∧ u ≤ h ∧ ∀ t d, d ≤ c-2 → u t ≤ c*t+d → h t ≤ c*t+d := by
  let I := Icc 1 B
  have : Nonempty I := ⟨⟨B,mem_Icc.mpr ⟨hb,le_rfl⟩⟩⟩
  let a (i : I) := i.val
  let b (i : I) := h i.val-c*i.val
  have he (i : I) : c*a i+b i = h i.val := Nat.add_sub_of_le (hl _)
  obtain ⟨V,k,G,ho,hg⟩ := prefix_product (a:=a) (b:=b) hc
    (fun i => (mem_Icc.mp i.property).1) hs hr (fun i => (he i).ge)
  refine ⟨foldPrice G,⟨V,k,G,fun _ => rfl⟩,hd _ (foldPrice.series G) ?_,
    fun t d l y => hg t d l (foldPrice.le.mp y)⟩
  intro s hx hy
  let i : I := ⟨s,mem_Icc.mpr ⟨hx,hy⟩⟩
  exact (ho i).bound.trans_eq (he i)

end FracDenom.Higher
