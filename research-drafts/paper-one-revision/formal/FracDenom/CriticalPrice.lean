/-
All subsets of a fixed finite interval have the same original
prices. The first tight fold and the period also stay fixed.
-/
import FracDenom.CriticalBills
import FracDenom.GridLink

open SimpleGraph Finset
namespace FracDenom.Critical
open Swing
variable {V Ω : Type} {G : SimpleGraph V} {x y : V}
    {p L s t g D : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}

theorem Tests.named (h : Tests G x y f f E) (hs : s ∉ E) [Fintype Ω] [DecidableEq Ω]
    {X Y : Finset Ω} (hx : X.card = s) (hy : Y.card = s) :
    PairSets G x y s X Y ↔ f s ≤ Fintype.card Ω := by
  rw [PairSets.iff hx hy]
  exact ⟨h.floor _ _ _,fun e => Occurs.pad
    (h.free s hs _ ((card_le_card inter_subset_left).trans_eq hx)) e⟩

variable [Fintype V]

theorem Tests.price (h : Tests G x y f f E) (s : ℕ) : foldPrice G s = f s := by
  classical
  apply le_antisymm
  · obtain ⟨z,Ω,i,_,w,hn,_⟩ := h.fits s
    exact HasFold.bound ⟨Ω,i,hn,⟨w⟩⟩
  obtain ⟨Ω,i,hn,⟨w⟩⟩ := foldPrice.has G s
  exact h.floor s _ (w.joint x y) ⟨Ω,i,inferInstance,w,hn,fun _ => rfl⟩

theorem Tests.edit (h : Tests G x y f f E) (hd : x ≠ y) (s : ℕ) :
    foldPrice (G ⊔ edge x y) s = f s + if s ∈ E then 1 else 0 := by
  classical
  have hb := foldPrice.has (G ⊔ edge x y) s
  have hl := h.floor s _ 0 ((pairCount.join_iff hd).mpr hb)
  split
  · rename_i hs
    have hh := ((pairCount.join_iff hd).mp (h.extra s)).bound
    have hn : ¬foldPrice (G ⊔ edge x y) s ≤ f s :=
      fun e => h.fails s hs ((pairCount.join_iff hd).mpr (foldPrice.le.mp e))
    omega
  rename_i hs
  rw [add_zero]
  exact le_antisymm ((pairCount.join_iff hd).mp (h.free s hs 0 (Nat.zero_le _))).bound hl

def rate (p L : ℕ) := 4+(L+1)*(8*p+6)

theorem budget_at (h : p ∣ s) (L : ℕ) : budget p L s = rate p L*s := by
  rw [budget,base_eq _ _ h,rate,add_mul 4,mul_assoc]

theorem budget_gap (hp : 0 < p) (h : ¬p ∣ s) (L : ℕ) : rate p L*s < budget p L s := by
  rw [rate,add_mul,mul_assoc,budget]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (base_strict _ _ h hp) (by omega)) _

theorem outside (hp : 2*L < p) (he : ∀ t ∈ E, 0 < t ∧ t ≤ L) (h : p ∣ s) : s ∉ E := by
  intro e
  obtain ⟨hl,hu⟩ := he _ e
  have := Nat.le_of_dvd hl h
  omega

variable [DecidableEq V]

theorem Tests.values (h : Tests G x y (budget p L) (budget p L) E) (hd : x ≠ y)
    (hp : 2*L < p) (he : ∀ t ∈ E, 0 < t ∧ t ≤ L) :
    fracChromaticNumber G = rate p L ∧ fracChromaticNumber (G ⊔ edge x y) = rate p L := by
  have h₁ : 0 < p := by omega
  have hl (s) : rate p L*s ≤ budget p L s := by
    by_cases e : p ∣ s
    · exact (budget_at e L).ge
    exact (budget_gap h₁ e L).le
  refine ⟨value G h₁ (fun s => by rw [h.price]; exact hl s)
    (by rw [h.price,budget_at (dvd_refl p)]),value _ h₁ ?_ ?_⟩
  · exact fun s => by rw [h.edit hd]; exact (hl s).trans (Nat.le_add_right ..)
  rw [h.edit hd,budget_at (dvd_refl p),ite_eq_right (outside hp he (dvd_refl p)),add_zero]

theorem Tests.tight (h : Tests G x y (budget p L) (budget p L) E) (hd : x ≠ y)
    (hp : 2*L < p) (he : ∀ t ∈ E, 0 < t ∧ t ≤ L) (s : ℕ) :
    (TightFold G s ↔ p ∣ s) ∧ (TightFold (G ⊔ edge x y) s ↔ p ∣ s) := by
  obtain ⟨h₁,h₂⟩ := h.values hd hp he
  rw [foldPrice.tight_iff,foldPrice.tight_iff,h.price,h.edit hd,h₁,h₂,
    ← Nat.cast_mul,Nat.cast_inj,Nat.cast_inj]
  by_cases e : p ∣ s
  · simp [e,budget_at e L,outside hp he e]
  have := budget_gap (by omega) e L
  omega

end FracDenom.Critical
