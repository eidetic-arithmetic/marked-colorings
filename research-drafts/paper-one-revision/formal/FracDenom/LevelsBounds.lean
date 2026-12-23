/-
Every failed lower bound through the allowed excess would give a forbidden additive expression.
-/
import FracDenom.LevelsTail
import FracDenom.BlocksImplication

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

variable {K : Type} [Fintype K] {a b : K → ℕ}

omit [Fintype K] in
theorem amount (hs : PriceSeries h) (ho : ∀ i, h (a i) ≤ c*a i+b i) (v : K → ℕ)
    (T : Finset K) :
    h (∑ i ∈ T, a i*v i) ≤ c*(∑ i ∈ T, a i*v i) + ∑ i ∈ T, b i*v i := by
  classical
  induction T using Finset.induction with
  | empty => simp [hs.zero]
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi,mul_add,add_add_add_comm]
    apply (hs.add _ _).trans
    apply Nat.add_le_add _ ih
    have hk := (hs.mult_le (v i) (a i)).trans (Nat.mul_le_mul_left _ (ho i))
    rwa [mul_comm (v i) (a i),mul_comm (v i) _,add_mul,mul_assoc] at hk

theorem below (hs : PriceSeries h) (ho : ∀ i, h (a i) ≤ c*a i+b i)
    (hfit : Blocks.Fits a b t d) : h t ≤ c*t+d := by
  obtain ⟨v,hv,he⟩ := hfit
  have hu := amount hs ho v univ
  rw [hv] at hu
  exact hu.trans (Nat.add_le_add_left he _)

theorem realize_lower (hs : PriceSeries h) (hl : Floor c h) (hb : 0 < B)
    (hd : Determined h B) : ∃ u, Price u ∧ u ≤ h ∧
    ∀ t d, d+2 < c → u t ≤ c*t+d → h t ≤ c*t+d := by
  let I := Icc 1 B
  have : Nonempty I := ⟨⟨B,mem_Icc.mpr ⟨hb,le_rfl⟩⟩⟩
  let a (i : I) := i.val
  let b (i : I) := h i.val-c*i.val
  have he (i : I) : c*a i+b i = h i.val := Nat.add_sub_of_le (hl _)
  obtain ⟨V,k,G,ho,hg⟩ := Blocks.witness (s := a) c (fun i => (mem_Icc.mp i.property).1) b
  refine ⟨foldPrice G,⟨V,k,G,fun _ => rfl⟩,hd _ (foldPrice.series G) ?_,?_⟩
  · intro s hx hy
    let i : I := ⟨s,mem_Icc.mpr ⟨hx,hy⟩⟩
    exact (ho i).bound.trans_eq (he i)
  intro t d h1 h2
  exact below hs (fun i => (he i).ge) (hg t d h1 (foldPrice.le.mp h2))

end FracDenom.Levels
