/-
The order is sharp jointly in matching size and exceptional
fold. The only obstruction for a shared first fold is replication.
-/
import FracDenom.ParityClassify
import FracDenom.DialsLower

open SimpleGraph Finset
namespace FracDenom.Parity
open Diagram Base3

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {j q d D g N : ℕ} {e : Fin j → V × V}

structure Spot (q : ℕ) (G : SimpleGraph V) (e : Fin j → V × V) : Prop where
  switches : Optional G e
  frac : ∀ A, fracChromaticNumber (Diagram.select G e A) = 3
  hit : TightFold G q
  price : ∀ A s, foldPrice (Diagram.select G e A) s =
    foldPrice G s + if A = univ ∧ s = q then 1 else 0

theorem spot (h : Installed (coins d q) (rest d q) D g G e)
    (hj : 0 < j) (hd : 0 < d) (hq : 0 < q) (hn : ¬ d ∣ q) :
    Spot q G e := by
  classical
  have ha : (∅ : Finset (Fin j)) ≠ univ := by
    intro hu
    exact notMem_empty (⟨0,hj⟩ : Fin j) (by rw [hu]; exact mem_univ _)
  refine ⟨h.switches,h.frac hd first_coin first_rest,?_,?_⟩
  · have ht : TightFold (Diagram.select G e ∅) q :=
      (h.scales hd first_coin first_rest).mpr ⟨second_coin,fun h => (ha h).elim⟩
    rwa [select_empty] at ht
  · intro A s
    have he := isolated h hd hq hn ∅ s
    simp [select_empty,ha] at he
    rw [he,isolated h hd hq hn]

theorem Spot.lower (h : Spot q G e) (hj : 0 < j) (hq : 0 < q) :
    2*j ≤ Fintype.card V ∧ forcingSize q ≤ 16*Fintype.card V := by
  have hc := Fintype.card_le_of_injective _ h.switches.independent
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm] at hc
  refine ⟨hc,Dials.first_failure (H := Diagram.select G e univ) (G := G)
    (e ⟨0,hj⟩).1 hq ?_ ?_⟩
  · rw [h.price]; simp
  · intro s _ hs
    rw [h.price]
    simp [hs.ne]

theorem Spot.first (h : Spot q G e) (hq : 0 < q)
    (hf : ∀ A, FirstFold (Diagram.select G e A) d) :
    0 < d ∧ d < q ∧ ¬ d ∣ q := by
  have h₁ := hf ∅
  rw [select_empty] at h₁
  have h₂ := hf univ
  have h₃ := h.frac ∅
  rw [select_empty] at h₃
  have h₄ : foldPrice G d = foldPrice (Diagram.select G e univ) d := by
    have h₅ := foldPrice.tight_iff.mp h₁.2.1
    have h₆ := foldPrice.tight_iff.mp h₂.2.1
    rw [h₃] at h₅
    rw [h.frac] at h₆
    exact Nat.cast_injective (h₅.trans h₆.symm)
  have hn : ¬ d ∣ q := by
    rintro ⟨k,rfl⟩
    have hu := h.price univ (d*k)
    rw [ite_eq_left (by simp),mul_comm d k,foldPrice.mult h₁.2.1,foldPrice.mult h₂.2.1,h₄] at hu
    omega
  exact ⟨h₁.1,lt_of_le_of_ne (h₁.2.2 q hq h.hit) (by rintro rfl; exact hn (dvd_refl _)),hn⟩

def Common (d q j N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (e : Fin j → V × V),
    Fintype.card V = N ∧ Spot q G e ∧ ∀ A, FirstFold (Diagram.select G e A) d ∧
      (Diagram.select G e A).Connected ∧ DegLE (Diagram.select G e A) 181793 ∧
      girth N ≤ (Diagram.select G e A).egirth

theorem common_iff (hj : 0 < j) (hq : 0 < q)
    (hn : 14000000000000000 * forcingSize q + 1000*j ≤ (N:ℝ)) :
    Common d q j N ↔ 0 < d ∧ d < q ∧ ¬ d ∣ q := by
  constructor
  · rintro ⟨V,i,k,G,e,_,h,hf⟩
    exact h.first hq fun A => (hf A).1
  · rintro ⟨hd,hu,hne⟩
    obtain ⟨V,i,k,G,e,hv,h⟩ := one hd hq (by omega) hn
    exact ⟨V,i,k,G,e,hv,spot h hj hd hq hne,fun A =>
      ⟨unchanged_first h hd hu.le A,h.settings A⟩⟩

theorem exception (hj : 0 < j) (hq : 0 < q)
    (hn : 14000000000000000 * forcingSize q + 1000*j ≤ (N:ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (e : Fin j → V × V),
      Fintype.card V = N ∧ Spot q G e ∧
        Installed (coins (q+1) q) (rest (q+1) q) 181793 (girth N) G e := by
  obtain ⟨V,i,k,G,e,hv,h⟩ := one (Nat.succ_pos q) hq le_rfl hn
  exact ⟨V,i,k,G,e,hv,spot h hj (Nat.succ_pos q) hq
    (fun he => Nat.not_succ_le_self _ (Nat.le_of_dvd hq he)),h⟩

end FracDenom.Parity
