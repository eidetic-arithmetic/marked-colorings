/-
Reading all independent tests in the lower levels from the additive filtration.
-/
import FracDenom.LevelsFamily
import FracDenom.LevelsTight

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}
variable {T : ℕ → Set ℕ} {i j : ℕ}

def New (T : ℕ → Set ℕ) (t i : ℕ) :=
  0 < t ∧ ∀ a b j k : ℕ, 0 < a → 0 < b → a+b=t → a ∈ T j → b ∈ T k → i < j+k

variable (a : Family c T)

theorem Family.strict (t : ℕ) : Strict (fees c a.fee) t ↔ New T t (a.fee t) := by
  unfold Strict New
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i j k l hi hj he hu hv
    have hh := h i j hi hj he.symm
    have hx := a.low hu
    have hy := a.low hv
    unfold fees at hh
    have hz : c*t=c*i+c*j := by rw [← he,mul_add]
    omega
  intro h i j hi hj he
  have hh := h i j _ _ hi hj he.symm (a.at_fee i) (a.at_fee j)
  have ht : c*t=c*i+c*j := by rw [he,mul_add]
  unfold fees
  omega

theorem Family.independent (hc : 3 ≤ c) (hb : ∀ t ∈ E, t ∈ T (c-3)) :
    Universal (fees c a.fee) E ↔ ∀ t ∈ E, New T t (a.fee t) := by
  have hu (t) (ht : t ∈ E) : fees c a.fee t < c*t+(c-2) := by
    have := a.low (hb _ ht)
    unfold fees
    omega
  rw [Levels.independent hc (a.price hc) a.read.1 hu]
  exact forall_congr' fun t => forall_congr' fun _ => a.strict t

theorem Family.matching {X J : Type} [Fintype X] [Fintype J]
    (hc : 3 ≤ c) (hb : ∀ t ∈ E, t ∈ T (c-3)) (hn : ∀ t ∈ E, New T t (a.fee t))
    (R : Policy (fees c a.fee) X J) :
    Realizes (fees c a.fee) E R ↔ Coherent E R :=
  (a.independent hc hb).mpr hn _ _ R

def oddFee (c s : ℕ) := if 2 ∣ s then 0 else c-1

theorem sharp (hc : 3 ≤ c) :
    PriceSeries (oddFee c) ∧ (∀ s, oddFee c s ≤ c-1) ∧ oddFee c 2 = 0 ∧
      ¬ Price (fees c (oddFee c)) := by
  have h₁ : oddFee c 1 = c-1 := by simp [oddFee]
  have h₂ : oddFee c 2 = 0 := by simp [oddFee]
  refine ⟨⟨by simp [oddFee],?_⟩,fun s => by unfold oddFee; split <;> omega,h₂,?_⟩
  · intro i j
    unfold oddFee
    split_ifs <;> omega
  rintro ⟨V,i,G,h⟩
  have he : HasFold G (1+1) (c*(1+1)) := foldPrice.le.mp (by
    change foldPrice G 2 ≤ _
    rw [h,fees,h₂,add_zero])
  have hu := (descent hc he).bound
  rw [h,fees,h₁] at hu
  omega

end FracDenom.Levels
