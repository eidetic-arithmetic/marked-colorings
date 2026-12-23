/-
A color name follows one of two states along a path. It must
stay at a zero and change at a full count. A single unconstrained
step can change the parity of the entire walk.
-/
import FracDenom.ParitySignal

open Finset
namespace FracDenom.Parity

variable {j s : ℕ} {z : Fin j → ℕ}

def Flexible (s : ℕ) (z : Fin j → ℕ) :=
  (∃ i, 0 < z i ∧ z i < s) ∨ (univ.filter (fun i => z i = s)).card % 2 = 1

def Route (s : ℕ) (z : Fin j → ℕ) (p : Fin (j+1) → Bool) :=
  p 0 ≠ p (Fin.last j) ∧ ∀ i : Fin j,
    (z i = 0 → p i.castSucc = p i.succ) ∧ (z i = s → p i.castSucc ≠ p i.succ)

def steps (p : Fin (j+1) → Bool) := univ.filter fun i : Fin j => p i.castSucc ≠ p i.succ

theorem walk (p : Fin (j+1) → Bool) :
    p 0 ≠ p (Fin.last j) ↔ (steps p).card % 2 = 1 := by
  let w (i : Fin (j+1)) := (p i).toNat
  let c (i : Fin j) := if p i.castSucc ≠ p i.succ then 1 else 0
  have he (i : Fin j) : w i.castSucc + w i.succ =
      c i + 2*(w i.castSucc*w i.succ) := by
    unfold w c
    cases p i.castSucc <;> cases p i.succ <;> decide
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  have hw := (Fin.sum_univ_succ w).symm.trans (Fin.sum_univ_castSucc w)
  have hc : (steps p).card = ∑ i, c i := by simp only [steps,c,Finset.sum_boole,Nat.cast_id]
  rw [sum_add_distrib,sum_add_distrib,← hc,← mul_sum] at hh
  have h₀ : w 0 = (p 0).toNat := rfl
  have h₁ : w (Fin.last j) = (p (Fin.last j)).toNat := rfl
  cases h : p 0 <;> cases k : p (Fin.last j) <;>
    simp only [h,k,Bool.toNat_false,Bool.toNat_true] at h₀ h₁ <;> simp <;> omega

theorem follow (F : Finset (Fin j)) :
    ∃ p : Fin (j+1) → Bool, steps p = F := by
  let p : Fin (j+1) → Bool :=
    Fin.induction false fun i b => if i ∈ F then !b else b
  have he (i : Fin j) : p i.succ = if i ∈ F then !(p i.castSucc) else p i.castSucc := by
    simp only [p,Fin.induction_succ]
  refine ⟨p,?_⟩
  ext i
  by_cases hi : i ∈ F <;> simp [steps,he,hi]

theorem of_route (hz : ∀ i, z i ≤ s) {p : Fin (j+1) → Bool} (h : Route s z p) :
    Flexible s z := by
  by_cases hi : ∃ i, 0 < z i ∧ z i < s
  · exact Or.inl hi
  have hh : univ.filter (fun i => z i = s) = steps p := by
    ext i
    simp only [mem_filter,mem_univ,true_and,steps]
    exact ⟨(h.2 i).2,fun e => by
      have hu := hz i
      have hp := mt (h.2 i).1 e
      exact by_contra fun hn => hi ⟨i,by omega,by omega⟩⟩
  exact Or.inr (hh.symm ▸ (walk p).mp h.1)

theorem route (hs : 0 < s) (h : Flexible s z) :
    ∃ p : Fin (j+1) → Bool, Route s z p := by
  let U := univ.filter fun i => z i = s
  have pick : ∃ F : Finset (Fin j), F.card % 2 = 1 ∧
      ∀ i, (z i = 0 → i ∉ F) ∧ (z i = s → i ∈ F) := by
    by_cases e : U.card % 2 = 1
    · exact ⟨U,e,fun i => ⟨fun he => by simp [U,he,hs.ne],fun he => by simp [U,he]⟩⟩
    obtain ⟨i,hi,hu⟩ := h.resolve_right e
    have hm : i ∉ U := by simp [U,hu.ne]
    refine ⟨insert i U,by rw [card_insert_of_notMem hm]; omega,fun k => ⟨fun hk => ?_,?_⟩⟩
    · have hk' : k ≠ i := by intro H; subst k; omega
      simp [U,hk,hk',hs.ne]
    · intro hk
      exact mem_insert_of_mem (by simp [U,hk])
  obtain ⟨F,hf,he⟩ := pick
  obtain ⟨p,hp⟩ := follow F
  refine ⟨p,(walk p).mpr (by rw [hp]; exact hf),fun i => ?_⟩
  have hi : i ∈ F ↔ p i.castSucc ≠ p i.succ := by rw [← hp]; simp [steps]
  exact ⟨fun hz => not_not.mp (mt hi.mpr ((he i).1 hz)),fun hz => hi.mp ((he i).2 hz)⟩

end FracDenom.Parity
