/- Assemble an independent Walsh/count bank by comparing its wire counts. -/
import FracDenom.DigitBank
import FracDenom.SectorCombine
import FracDenom.ClauseSystem
import FracDenom.Forcing3

open Finset
namespace FracDenom.WalshCircuit.DigitBank
noncomputable section

variable (h k : ℕ) (pin : Bool)

abbrev CV := Count.GlueVar (Count.sum2Port (rows h k pin))
def prog : Count.Prog (CV h k pin) :=
  Count.pinnedSum2System (rows h k pin) (zeroV h) (fullV h)

abbrev Clause := WV h × Bool × Bool
abbrev CW := ClauseSystem.Wire (WV h) (Clause h) Empty
abbrev CC := ClauseSystem.Triple (Clause h) Empty

def clauses : Sectors.Sys (CW h) (CC h) Empty := ClauseSystem.sys circuit.lit Empty.elim

def links (v : WV h) : CW h × SectorProg.PW (prog h k pin) :=
  (ClauseSystem.old v,SectorProg.wv (Sum.inl (gateV h v)))

def system := Sectors.combine (clauses h) (SectorProg.sys (prog h k pin)) (links h k pin)

abbrev SW := CW h ⊕ SectorProg.PW (prog h k pin)
abbrev SC := CC h ⊕ SectorProg.PC (prog h k pin)
abbrev SE := Empty ⊕ SectorProg.PE (prog h k pin) ⊕ WV h

abbrev readWire (v : Var h) : SW h k pin :=
  Sum.inr (SectorProg.wv (Sum.inl v))

abbrev unitWire := readWire h k pin (unitV h)
abbrev outWire := readWire h k pin (prefixV h (Fin.last (r h)))

theorem system_sound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → SW h k pin → Bool)
    (hk : k < (r h)^(r h)) (hm : (system h k pin).Meets p σ) :
    (∑ o ∈ univ.filter (fun o => σ o (outWire h k pin) = true), p o) =
      k * (∑ o ∈ univ.filter (fun o => σ o (unitWire h k pin) = true), p o) ∧
    (pin = true → (∑ o ∈ univ.filter (fun o => σ o (outWire h k pin) = true), p o) = 1) := by
  obtain ⟨hC,hP,hl⟩ := (Sectors.combine_meets _ _ _ _ _).1 hm
  let α : Ω → WV h → Bool := fun o v => σ o (Sum.inl (ClauseSystem.old v))
  let U : CV h k pin → ℝ := fun v => ∑ o ∈ univ.filter (fun o => σ o (Sum.inr (SectorProg.wv v)) = true), p o
  let z : Var h → ℝ := fun v => U (Sum.inl v)
  have hsol := SectorProg.sound (prog h k pin) hP
  obtain ⟨hrows,hz,hfull⟩ := Count.pinnedSum2_sound (rows h k pin) hsol
  have hval : ∀ o, p o ≠ 0 → α o = val (α o) := fun o ho =>
    eq_val (ClauseSystem.sound _ _ _ (hC.ok o ho))
  have hg (v : WV h) : z (gateV h v) = Ex p α (fun τ => ind (τ v)) := by
    unfold Ex
    rw [ind_sum_filter]
    exact (hl v).symm
  have he := sound h p α z k pin hk hz hval hg hrows
  refine ⟨he,?_⟩
  intro hp
  subst pin
  exact pin_read h z k hz hfull hrows

theorem system_complete (s t : ℕ) (hr : 4 ≤ r h) (hk : k*t ≤ s)
    (hsmall : k < (r h)^(r h)) (ht : r h*t ≤ s) (hpin : pin = true → k*t = s) :
    ∃ σ : Fin s → SW h k pin → Bool, (∀ i, (system h k pin).Ok (σ i)) ∧
      (∀ e, (univ.filter fun i => σ i ((system h k pin).eqn e).1 = true).card =
        (univ.filter fun i => σ i ((system h k pin).eqn e).2 = true).card) ∧
      (univ.filter fun i => σ i (unitWire h k pin)).card = t ∧
      (univ.filter fun i => σ i (outWire h k pin)).card = k*t := by
  obtain ⟨α,z,hs,hz,hf,hu,hout,hb,hrows,hg⟩ := complete h k t s pin hr hk hsmall ht hpin
  obtain ⟨u,hsol,hread⟩ := Count.pinnedSum2_complete (rows h k pin) z hb (zeroV h) (fullV h) hz hf hrows
  obtain ⟨hok,hcount,hc⟩ := SectorProg.complete (prog h k pin) hsol
  let σ := fun i => ClauseSystem.extend circuit.lit Empty.elim (α i) (hs i)
  let τ : Fin s → SectorProg.PW (prog h k pin) → Bool := fun i => SectorProg.trial (prog h k pin) u i
  have hlink (v : WV h) : (univ.filter fun i => σ i (links h k pin v).1 = true).card =
      (univ.filter fun i => τ i (links h k pin v).2 = true).card := by
    change (univ.filter fun i => α i v = true).card =
      (univ.filter fun i => τ i (SectorProg.wv (Sum.inl (gateV h v))) = true).card
    rw [hc,hread,hg]
  obtain ⟨υ,ho,he,_,hR⟩ := Sectors.combine_int (clauses h) (SectorProg.sys (prog h k pin))
    (links h k pin) σ τ (fun i => ClauseSystem.extend_ok _ _ _ _) hok (fun e => e.elim) hcount hlink
  refine ⟨υ,ho,he,?_,?_⟩
  · change (univ.filter fun i => υ i (Sum.inr (SectorProg.wv (Sum.inl (unitV h)))) = true).card = t
    simp_rw [hR]
    change (univ.filter fun i : Fin s => SectorProg.trial (prog h k pin) u i (SectorProg.wv (Sum.inl (unitV h))) = true).card = t
    rw [hc,hread,hu]
  · change (univ.filter fun i => υ i (Sum.inr (SectorProg.wv (Sum.inl (prefixV h (Fin.last (r h)))))) = true).card = k*t
    simp_rw [hR]
    change (univ.filter fun i : Fin s => SectorProg.trial (prog h k pin) u i (SectorProg.wv (Sum.inl (prefixV h (Fin.last (r h))))) = true).card = k*t
    rw [hc,hread,hout]

theorem var_card : Fintype.card (Var h) ≤ 70 * r h := by
  have hv := card_le (h := h)
  have hh := Nat.lt_two_pow_self (n := h)
  have hr := Nat.two_pow_pos h
  simp only [Var,Fintype.card_sum,Fintype.card_fin]
  simp only [r] at *
  omega

theorem row_card : Fintype.card (Row h) ≤ 9 * r h := by
  have hh := Nat.lt_two_pow_self (n := h)
  have hr := Nat.two_pow_pos h
  simp only [Row,Fintype.card_sum,Fintype.card_fin]
  simp only [r] at *
  omega

open Classical in
theorem prog_cost : Base3.cost (prog h k pin) ≤ 10000 * r h := by
  have hh := Count.pinnedSum2_cost (rows h k pin) (zeroV h) (fullV h)
  have hv := var_card h
  have hc := row_card h
  have hr := Nat.two_pow_pos h
  change Base3.cost (prog h k pin) ≤ _ at *
  simp only [r] at *
  omega

theorem clause_card : Fintype.card (Sectors.Tab (CW h) (CC h) Empty × Fin 3) ≤ 20000 * r h := by
  have hv := card_le (h := h)
  have hr := Nat.two_pow_pos h
  simp only [CW,CC,Clause,ClauseSystem.Wire,ClauseSystem.Triple,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,Fintype.card_empty]
  simp only [r] at *
  omega

open Classical in
theorem system_card : Fintype.card (Sectors.Tab (SW h k pin) (SC h k pin) (SE h k pin) × Fin 3)
    ≤ 31000 * r h := by
  have hp := prog_cost h k pin
  have hc := clause_card h
  have hv := card_le (h := h)
  have hcost : Fintype.card (Sectors.Tab (SectorProg.PW (prog h k pin))
    (SectorProg.PC (prog h k pin)) (SectorProg.PE (prog h k pin)) × Fin 3) =
      Base3.cost (prog h k pin) := by
    simp only [Sectors.Tab,Sectors.Wire,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_unit,Fintype.card_bool,Base3.cost]
    ring
  have he := @Sectors.combine_card_le (CW h) (CC h) Empty
    (SectorProg.PW (prog h k pin)) (SectorProg.PC (prog h k pin))
      (SectorProg.PE (prog h k pin)) (WV h) _ _ _ _ _ _ _
  rw [hcost] at he
  exact he.trans (by simp only [r] at *; omega)

end
end FracDenom.WalshCircuit.DigitBank
