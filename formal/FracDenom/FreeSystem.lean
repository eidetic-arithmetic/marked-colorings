/-
A trial system of order r with a control and an output. At control
frequency zero the output is forced to zero. At control count one the
output may have any count below r^r, up to the size of the sample.
-/
import FracDenom.FreeDigits
import FracDenom.Spare

open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000

namespace FracDenom
namespace Direct
open Sectors
variable {W C E : Type}

def Batch (Y : Sys W C E) {s : ℕ} (σ : Fin s → W → Bool) : Prop :=
  (∀ i, Y.Ok (σ i)) ∧ ∀ e, freq σ (Y.eqn e).1 = freq σ (Y.eqn e).2

def mass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W → Bool) (w : W) :=
  ∑ o ∈ univ.filter (fun o => σ o w = true), p o

structure Control (Y : Sys W C E) (u y : W) (L : ℕ) : Prop where
  sound : ∀ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool),
    Y.Meets p σ → mass p σ u = 0 → mass p σ y = 0
  fixed : ∃ σ, Y.Ok σ ∧ (∀ e, σ (Y.eqn e).1 = σ (Y.eqn e).2) ∧ σ u = false ∧ σ y = false
  openAt : ∀ s, 1 ≤ s → s ≤ L → ∃ σ : Fin s → W → Bool, Batch Y σ ∧ freq σ u = 1 ∧ freq σ y = s

lemma freq_one (σ : Fin 1 → W → Bool) (w : W) : freq σ w = (σ 0 w).toNat := by
  unfold freq
  rw [show (univ : Finset (Fin 1)) = {0} by decide,Finset.filter_singleton]
  cases σ 0 w <;> simp

lemma batch_single {Y : Sys W C E} {σ : Fin 1 → W → Bool}
    (h : Batch Y σ) (u y : W) (hu : freq σ u = 0) (hy : freq σ y = 0) :
    Y.Ok (σ 0) ∧ (∀ e, σ 0 (Y.eqn e).1 = σ 0 (Y.eqn e).2) ∧ σ 0 u = false ∧ σ 0 y = false := by
  have inj : Function.Injective Bool.toNat := by decide
  refine ⟨h.1 _,fun e => inj ?_,inj ?_,inj ?_⟩
  · simpa only [freq_one] using h.2 e
  · rw [← freq_one,hu]; rfl
  · rw [← freq_one,hy]; rfl

end Direct

namespace WalshCircuit.FreeDigits
noncomputable section
open Direct DigitBank
variable (h : ℕ)

abbrev Aux := Count.GlueVar (Count.sum2Port (table h))
def program : Count.Prog (Aux h) := Count.pinnedSum2System (table h) (zero h) (full h)

def link (v : WV h) : CW h × SectorProg.PW (program h) :=
  (ClauseSystem.old v,SectorProg.wv (Sum.inl (old h (gateV h v))))

def sys := Sectors.combine (clauses h) (SectorProg.sys (program h)) (link h)
abbrev W := CW h ⊕ SectorProg.PW (program h)
abbrev C := CC h ⊕ SectorProg.PC (program h)
abbrev E := Empty ⊕ SectorProg.PE (program h) ⊕ WV h
abbrev wire (v : X h) : W h := Sum.inr (SectorProg.wv (Sum.inl v))

theorem sys_sound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W h → Bool)
    (hm : (sys h).Meets p σ) (hu : mass p σ (wire h (pulse h)) = 0) :
    mass p σ (wire h (out h)) = 0 := by
  obtain ⟨hC,hP,hl⟩ := (Sectors.combine_meets _ _ _ _ _).mp hm
  let α : Ω → WV h → Bool := fun o v => σ o (Sum.inl (ClauseSystem.old v))
  let z : X h → ℝ := fun v => mass p σ (wire h v)
  have hsol := SectorProg.sound (program h) hP
  obtain ⟨hrows,hz,-⟩ := Count.pinnedSum2_sound (table h) hsol
  have hval : ∀ o, p o ≠ 0 → α o = val (α o) := fun o ho =>
    eq_val (ClauseSystem.sound _ _ _ (hC.ok o ho))
  have hg (v : WV h) : z (old h (gateV h v)) = Ex p α (fun τ => ind (τ v)) := by
    unfold Ex
    rw [ind_sum_filter]
    exact (hl v).symm
  exact sound h p α z (fun i => (hsol.2 (.inl i)).1) hz hval hg hrows hu

theorem sys_complete {s u m : ℕ} (hR : Realizes h s u m) :
    ∃ σ : Fin s → W h → Bool, Batch (sys h) σ ∧
      freq σ (wire h (pulse h)) = u ∧ freq σ (wire h (out h)) = m := by
  obtain ⟨α,z,hs,hz,hf,hu,hout,hb,hrows,hg⟩ := hR
  obtain ⟨x,hsol,hread⟩ :=
    Count.pinnedSum2_complete (table h) z hb (zero h) (full h) hz hf hrows
  obtain ⟨hok,hcount,hc⟩ := SectorProg.complete (program h) hsol
  let σ := fun i => ClauseSystem.extend circuit.lit Empty.elim (α i) (hs i)
  let τ := fun i : Fin s => SectorProg.trial (program h) x i
  have hlink (v : WV h) : (univ.filter fun i => σ i (link h v).1 = true).card =
      (univ.filter fun i => τ i (link h v).2 = true).card := by
    change (univ.filter fun i => α i v = true).card =
      (univ.filter fun i => τ i (SectorProg.wv (Sum.inl (old h (gateV h v)))) = true).card
    rw [hc,hread,hg]
  obtain ⟨υ,ho,he,-,hread'⟩ := Sectors.combine_int (clauses h) (SectorProg.sys (program h))
    (link h) σ τ (fun i => ClauseSystem.extend_ok _ _ _ _) hok (fun e => e.elim) hcount hlink
  have he' (v) : freq υ (wire h v) = z v := by
    unfold freq wire
    simp_rw [hread']
    rw [hc,hread]
  exact ⟨υ,⟨ho,he⟩,(he' _).trans hu,(he' _).trans hout⟩

theorem control {L : ℕ} (hr : 4 ≤ r h) (hL : L < (r h)^(r h)) :
    Control (sys h) (wire h (pulse h)) (wire h (out h)) L where
  sound _ _ p σ := sys_sound h p σ
  fixed := by
    obtain ⟨σ,hs,hu,hb⟩ := sys_complete h (closed h 1 hr)
    exact ⟨σ 0,batch_single hs _ _ hu hb⟩
  openAt s hs hle := sys_complete h (opened h hr hs le_rfl (hle.trans_lt hL))

open Classical in
theorem cost : Base3.cost (program h) ≤ 15000 * r h := by
  have hh := Count.pinnedSum2_cost (table h) (zero h) (full h)
  have hv := var_card h
  have hc := row_card h
  have hr := Nat.two_pow_pos h
  change Base3.cost (program h) ≤ _ at hh
  simp only [X,R,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hh hv hc
  simp only [r] at *
  omega

open Classical in
theorem count : Fintype.card (Sectors.Tab (W h) (C h) (E h) × Fin 3) ≤ 36000 * r h := by
  have hp := cost h
  have hc := clause_card h
  have hv := card_le (h := h)
  have hcost : Fintype.card (Sectors.Tab (SectorProg.PW (program h))
    (SectorProg.PC (program h)) (SectorProg.PE (program h)) × Fin 3) =
      Base3.cost (program h) := by
    simp only [Sectors.Tab,Sectors.Wire,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_unit,Fintype.card_bool,Base3.cost]
    ring
  have he := @Sectors.combine_card_le (CW h) (CC h) Empty
    (SectorProg.PW (program h)) (SectorProg.PC (program h))
      (SectorProg.PE (program h)) (WV h) _ _ _ _ _ _ _
  rw [hcost] at he
  exact he.trans (by simp only [r] at *; omega)

end
end WalshCircuit.FreeDigits
end FracDenom
