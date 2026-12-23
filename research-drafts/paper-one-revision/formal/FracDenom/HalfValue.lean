/-
An exact all-fold test gives the fractional ratio and the
rounded price at each fold. Two tiny tests exclude width two.
-/
import FracDenom.HalfBuild
import FracDenom.TwoPrice

open SimpleGraph
namespace FracDenom.Halves

variable {V : Type} {G : SimpleGraph V} {x y : V} {p q t : ℕ}

theorem reduced (t : ℕ) : Nat.Coprime (num t) (den t) := by
  change Nat.gcd (num t) (den t) = 1
  apply Nat.eq_one_of_dvd_one
  have hx := dvd_mul_of_dvd_right (Nat.gcd_dvd_left (num t) (den t)) 3
  have hy := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (num t) (den t)) 8
  have h := Nat.dvd_sub hx hy
  simpa [determinant] using h

theorem gap (t : ℕ) : (num t : ℝ)/den t - 8/3 = 1/(3*(den t : ℝ)) := by
  have hp : (0 : ℝ) < den t := by exact_mod_cast den_pos t
  have hd : 3*(num t : ℝ) = 8*den t+1 := by exact_mod_cast determinant t
  field_simp
  linarith

theorem width_test (h₁ : HasFold G 4 11) (h₂ : ¬ HasFold G 2 5) : ¬ TreewidthLE G 2 := by
  intro h
  have hh := (Two.unmarked (s := 4) (δ := 3) h).mp h₁
  apply h₂
  apply (Two.unmarked (s := 2) (δ := 1) h).mpr
  intro x w r he
  have := hh w he
  omega

theorem fractional [Fintype V] [DecidableEq V] (hq : 0 < q)
    (h : ∀ k n, HasFold G k n ↔ p*k ≤ q*n) :
    fracChromaticNumber G = p/(q : ℝ) := by
  refine le_antisymm (((h q p).mpr (Nat.mul_comm ..).le).ratio hq) ?_
  obtain ⟨s,hs,⟨n,hn,he⟩,-⟩ := small_tight_fold G
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hh : (p : ℝ)*s ≤ q*n := by exact_mod_cast (h s n).mp hn
  rw [he] at hh
  rw [div_le_iff₀ hq']
  apply le_of_mul_le_mul_right _ hs'
  linarith

theorem prices [Fintype V] (hq : 0 < q) (h : ∀ k n, HasFold G k n ↔ p*k ≤ q*n)
    (k : ℕ) : foldPrice G k = Rings.roundUp p q k := by
  have hh (n) : HasFold G k n ↔ Rings.roundUp p q k ≤ n := by rw [h,Rings.rounded hq]
  exact le_antisymm ((hh _).mpr le_rfl).bound ((hh _).mp (foldPrice.has G k))

variable [Fintype V]

theorem Witness.first (h : Witness G x y t) : ¬ TreewidthLE G 2 :=
  width_test ((h.folds 4 11).1.mpr (by decide)) (fun e => by have := (h.folds 2 5).1.mp e; omega)

theorem Witness.last (h : Witness G x y t) : ¬ TreewidthLE (G ⊔ edge x y) 2 := by
  have hd := (den_growth t).1
  have ht : 0 < (2 : ℕ)^t := by positivity
  have he := determinant t
  apply width_test ((h.folds 4 11).2.mpr (by omega))
  exact fun g => by have := (h.folds 2 5).2.mp g; omega

theorem Witness.price (h : Witness G x y t) (k : ℕ) :
    foldPrice G k = Rings.roundUp 8 3 k ∧
    foldPrice (G ⊔ edge x y) k = Rings.roundUp (num t) (den t) k :=
  ⟨prices (by decide) (fun s n => (h.folds s n).1) k,
    prices (den_pos t) (fun s n => (h.folds s n).2) k⟩

theorem Witness.values [DecidableEq V] (h : Witness G x y t) :
    fracChromaticNumber G = 8/3 ∧ fracChromaticNumber (G ⊔ edge x y) = (num t : ℝ)/den t ∧
    fracChromaticNumber (G ⊔ edge x y) - fracChromaticNumber G = 1/(3*(den t : ℝ)) := by
  have h₁ := fractional (p := 8) (q := 3) (by decide) (fun s n => (h.folds s n).1)
  have h₂ := fractional (den_pos t) (fun s n => (h.folds s n).2)
  norm_num at h₁
  rw [h₁,h₂]
  exact ⟨rfl,rfl,gap t⟩

end FracDenom.Halves
