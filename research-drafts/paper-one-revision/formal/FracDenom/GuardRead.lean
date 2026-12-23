/-
With the spare switch closed, read the selected sublist. Each
control comparison holds and the distinguished event is absent.
-/
import FracDenom.GuardSystem

open Finset
namespace FracDenom.Guard
open Branch

variable {W X : Type} {s Q M : ℕ} {K : Book W} {L : Book X} {b : X}

theorem tally_eq {Y : Type} (σ : Fin s → Y → Bool) (p : Test Y)
    [DecidablePred (fun i => p (σ i))] :
    tally σ p = (univ.filter (fun i => p (σ i))).card := by
  unfold tally
  congr 2

theorem sublist (σ : Fin s → Word W X) :
    ∃ τ : Fin (tally σ active) → X → Bool, ∀ p : Test X,
      tally τ p = tally σ (fun a => active a ∧ p (a ∘ control)) := by
  classical
  let S := univ.filter (fun i => active (σ i))
  let u : Fin (tally σ active) ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e := u.toEmbedding.trans (Function.Embedding.subtype _)
  let τ (x) := side σ (e x)
  refine ⟨τ,fun p => ?_⟩
  have h : (univ.filter fun x => p (τ x)).map e =
      univ.filter (fun i => active (σ i) ∧ p (σ i ∘ control)) := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (u x).property).2,(mem_filter.mp hx).2⟩
    · intro hi
      obtain ⟨hi,ha,hp⟩ := mem_filter.mp hi
      let j : S := ⟨i,mem_filter.mpr ⟨hi,ha⟩⟩
      have hu : e (u.symm j) = i := congrArg Subtype.val (u.apply_symm_apply j)
      refine mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,?_⟩,hu⟩
      unfold τ; rw [hu]; exact hp
  have he := congrArg card h
  rw [card_map] at he
  exact (tally_eq τ p).trans (he.trans (tally_eq σ (fun a => active a ∧ p (a ∘ control))).symm)

theorem no_extra {σ : Fin s → Word W X} (h : pay W X M s σ) (hz : Silent {aux 2} σ) :
    tally σ extra = 0 := by
  have hz' : tally σ spare = 0 :=
    none fun i => by rw [spare,hz _ (Set.mem_singleton _) i]; decide
  unfold pay at h
  rw [hz',mul_zero] at h
  exact Nat.eq_zero_of_le_zero h

theorem Rare.read (r : Rare L b Q M) {σ : Fin s → Word W X} (h : System K L b M s σ)
    (hz : Silent {aux 2} σ) : K.Good (main σ) := by
  have hv := no_extra h.1 hz
  obtain ⟨τ,hτ⟩ := sublist σ
  have hn := tally_not σ active
  have hl : L.Good τ := by
    intro i
    have hu := h.2.2.2 i
    unfold guard at hu
    simp only [hv,add_zero,select_hit] at hu
    change tally σ active ≤ ∑ j, tally τ (hit ((L.row i).body j))
    simp_rw [hτ]
    apply Nat.le_of_add_le_add_left (a := tally σ (fun a => ¬ active a))
    rw [add_comm _ (tally σ active),hn]
    exact hu
  have he : ∀ i, τ i b = false := by
    apply (tally_all τ (fun a => a b = false)).mp
    rw [hτ]
    have hs := h.2.1
    unfold stop at hs
    rw [hv,add_zero] at hs
    simp only [Function.comp_apply]
    omega
  have ha := r.necessary _ _ hl he
  intro i
  have hu := h.2.2.1 i
  unfold unlock at hu
  rwa [ha,zero_add] at hu

end FracDenom.Guard
