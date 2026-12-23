/-
Sharp order cost for periodic drops, including the exact first attaining fold.
-/
import FracDenom.TriplingPrefix

open Finset SimpleGraph
namespace FracDenom.Tripling


open Base3 Higher Levels
open Doubling (fee StrictAt allowance)
open scoped Classical
variable {n k m t d q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {C : Finset (Fin n)} {r : V} {P : ℕ → Prop} {f : ℕ → ℕ}

theorem scale [Fintype V] (c : C.card = 9)
    (s : (Fintype.card V : ℝ) ≤ (allowance 3 : ℝ) * forcingSize L) :
    (Fintype.card (Nodes C V) : ℝ) ≤ (coefficient n : ℝ) * forcingSize L := by
  rw [order c,coefficient,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)

theorem periodic (g : 9 ≤ n) (h : 0 < q) :
    ∃ (X : Type) (_ : Fintype X) (H : SimpleGraph X),
      H.Connected ∧ DegLE H (limitDegree n) ∧ Tripled n (q ∣ ·) (foldPrice H) ∧
      (Fintype.card X : ℝ) ≤ (coefficient n : ℝ) * forcingSize q := by
  obtain ⟨V,j,G,u,v,a,m⟩ := Doubling.periodic_graph (le_refl 3) h
  obtain ⟨C,r,p⟩ := setup g u
  exact ⟨_,inferInstance,graph C G r,connected g u _ _,degree p.nine v r,p.law a,scale p.nine m⟩

theorem Tripled.prefix (p : Tripled n (q ∣ ·) f) (h : L < q) : Miss n L f := by
  intro k t a b
  have r : ¬q ∣ k := fun i => by have := Nat.le_of_dvd a.pos i; omega
  rw [p a,fee,ite_eq_right r]

variable [Fintype V]

theorem Tripled.first [DecidableEq V] (p : Tripled n (q ∣ ·) (foldPrice G))
    (g : 9 ≤ n) (h : 0 < q) : FirstFold G (3*q) := by
  have b : 0 < 3*q := by omega
  refine ⟨b,(p.attain g b).mpr ⟨q,h,dvd_refl _,rfl⟩,?_⟩
  intro s l a
  obtain ⟨i,j,d,rfl⟩ := (p.attain g l).mp a
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd j d)

theorem Tripled.lower (p : Tripled n (q ∣ ·) (foldPrice G)) (g : 9 ≤ n) (h : 0 < q) :
    forcingSize (3*q) ≤ 4 * (Fintype.card V : ℝ) := by
  have v := (HasFold.each G 1).bound
  rw [p (show Slot 1 1 by unfold Slot; decide),cost,mul_one,one_mul] at v
  exact forcingSize_lower (by omega) (by omega) (p.first g h).bound

end FracDenom.Tripling
