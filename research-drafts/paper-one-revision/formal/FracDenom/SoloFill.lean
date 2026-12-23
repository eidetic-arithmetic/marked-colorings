/-
Every allowed entry comes from zero or one selected blocks.
The fixed switch that permits a spare is used only at fold one.
-/
import FracDenom.SoloWrite

open Finset
namespace FracDenom.Solo
open Branch
open Guard (active extra spare target aux)

variable {X : Type} {s t l z q : ℕ} {b : X} {L : Book X} {c : Bool}

def Accept (L : Book X) (b : X) (c : Bool) (s z : ℕ) :=
  ∃ σ, RuleAt L b s σ ∧ Silent (insert (aux 1) (Closed X c)) σ ∧
    (univ.filter fun i => σ i (target true) = true).card = z

theorem fill {τ : Fin t → X → Bool} (hτ : L.Good τ) (he : s = t + (l+l))
    (hz : z ≤ s) (hh : c = true → tally τ (fun a => a b = true) ≤ l+z) :
    Accept L b c s z := by
  subst s
  let σ := write τ l z c
  have hv : tally σ extra = 0 := Guard.none fun i => by simp [σ,write,extra,Guard.set,aux]
  have hx : tally σ (visible true) = z := (Guard.count_initial z fun i =>
    by simp [σ,visible,write,Guard.set,target,label]).trans (min_eq_right hz)
  have ht : tally σ (tick b) = tally τ (fun a => a b = true) :=
    (read_back τ l z c (fun a => a b = true)).symm
  obtain ⟨ha,hd,hu⟩ := amounts τ l z c
  refine ⟨σ,⟨(guard_iff σ τ hv ha.symm (read_back τ l z c)).mpr hτ,?_,?_,?_⟩,?_,?_⟩
  · rw [hd,hu,hv,add_zero]
  · rw [hd,hu,hv,add_zero]
  · rw [ht,hd,hx]
    cases c
    · have hy : tally (write τ l z false) (visible false) = t+(l+l) := Guard.every fun _ => rfl
      have hc := tally_not τ (fun a => a b = true)
      rw [hy]
      omega
    · exact (hh rfl).trans (Nat.le_add_right ..)
  · cases c <;> simp [Silent,Closed,σ,write,aux,label,target,Guard.set]
  · simpa [σ,write,Guard.set,target,label,min_eq_right hz] using Guard.prefix_count (t+(l+l)) z

theorem Timer.full (h : Timer L b q) (a : Table q c s z) : Accept L b c s z := by
  obtain ⟨hz,hs,he⟩ := a
  by_cases ho : s%2 = 0
  · let τ : Fin 0 → X → Bool := fun _ _ => false
    have hτ : L.Good τ := fun _ => Nat.zero_le _
    refine fill (l := s/2) hτ (by omega) hz fun _ => ?_
    have := tally_not τ (fun a => a b = true)
    omega
  · obtain ⟨τ,hτ,hh⟩ := h.sample
    have := h.odd
    refine fill (l := (s-q)/2) hτ (by omega) hz fun hc => ?_
    have := he hc
    omega

theorem unit (L : Book X) (b : X) (c : Bool) {z : ℕ} (hz : z ≤ 1) :
    ∃ σ, RuleAt L b 1 σ ∧ Silent (Closed X c) σ ∧
      (univ.filter fun i => σ i (aux 1) = true).card = 1 ∧
      (univ.filter fun i => σ i (target true) = true).card = z := by
  let σ : Fin 1 → Word X := fun i => Guard.set (label z true i) (fun _ => false) false true false
  have ht : tally σ (fun a => ¬ active a) = 1 := Guard.every (by simp [σ,active,aux,Guard.set])
  have hv : tally σ extra = 1 := Guard.every fun _ => rfl
  have hd : tally σ D = 0 := Guard.none (by simp [D,σ,spare,aux,Guard.set])
  have hh : tally σ (tick b) = 0 := Guard.none (by simp [tick,σ,active,aux,Guard.set])
  have he := parts σ
  refine ⟨σ,⟨?_,by omega,by omega,by omega⟩,?_,?_,?_⟩
  · intro i; unfold Guard.guard; rw [ht]; exact Nat.le_add_right ..
  · cases c <;> simp [Silent,Closed,σ,label,target,Guard.set]
  · simp [σ,Guard.set,aux]
  · simpa [σ,label,Guard.set,target,min_eq_right hz] using Guard.prefix_count 1 z

end FracDenom.Solo
