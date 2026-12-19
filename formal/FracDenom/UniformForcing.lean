/- Uniform exact rational forcing from two Walsh digit banks. -/
import FracDenom.DigitSystem
import FracDenom.Asymptotic3

open Finset SimpleGraph
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 2000000
namespace FracDenom.WalshCircuit.DigitBank
noncomputable section
variable (h p q : ℕ)

def pairLink (_ : Unit) : SW h p false × SW h q true :=
  (unitWire h p false, unitWire h q true)

def pairSystem := Sectors.combine (system h p false) (system h q true) (pairLink h p q)
abbrev pairW := SW h p false ⊕ SW h q true
abbrev pairC := SC h p false ⊕ SC h q true
abbrev pairE := SE h p false ⊕ SE h q true ⊕ Unit
abbrev pairOut : pairW h p q := Sum.inl (outWire h p false)

theorem pair_sound {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (σ : Ω → pairW h p q → Bool)
    (hq : 0 < q) (hp : p ≤ q) (hsmall : q < (r h)^(r h))
    (hm : (pairSystem h p q).Meets μ σ) :
    ∑ o ∈ univ.filter (fun o => σ o (pairOut h p q) = true), μ o = (p : ℝ) / q := by
  obtain ⟨hP,hQ,hl⟩ := (Sectors.combine_meets _ _ _ _ _).1 hm
  obtain ⟨hp',_⟩ := system_sound h p false μ _ (hp.trans_lt hsmall) hP
  obtain ⟨hq',hpin⟩ := system_sound h q true μ _ hsmall hQ
  have he := hl ()
  have h1 := hpin rfl
  simp only [Function.comp_apply] at hq' hp' h1
  change (∑ o ∈ univ.filter (fun o => σ o (Sum.inl (unitWire h p false)) = true), μ o) =
    ∑ o ∈ univ.filter (fun o => σ o (Sum.inr (unitWire h q true)) = true), μ o at he
  rw [h1,← he] at hq'
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hu : (∑ o ∈ univ.filter (fun o => σ o (Sum.inl (unitWire h p false)) = true), μ o) = 1 / q := by
    apply (eq_div_iff hqr).2
    linarith
  change (∑ o ∈ univ.filter (fun o => σ o (Sum.inl (outWire h p false)) = true), μ o) = _
  rw [hp',hu]
  ring

theorem pair_complete (hr : 4 ≤ r h) (hq : r h ≤ q) (hp : p ≤ q)
    (hsmall : q < (r h)^(r h)) :
    ∃ σ : Fin q → pairW h p q → Bool, (∀ i, (pairSystem h p q).Ok (σ i)) ∧
      (∀ e, (univ.filter fun i => σ i ((pairSystem h p q).eqn e).1 = true).card =
        (univ.filter fun i => σ i ((pairSystem h p q).eqn e).2 = true).card) ∧
      (univ.filter fun i => σ i (pairOut h p q)).card = p := by
  obtain ⟨σ,hσ,hσc,hσu,hσo⟩ := system_complete h p false q 1 hr (by simpa using hp)
    (hp.trans_lt hsmall) (by simpa using hq) (by simp)
  obtain ⟨τ,hτ,hτc,hτu,hτo⟩ := system_complete h q true q 1 hr (by simp)
    hsmall (by simpa using hq) (by simp)
  obtain ⟨υ,hυ,hυc,hL,_⟩ := Sectors.combine_int (system h p false) (system h q true)
    (pairLink h p q) σ τ hσ hτ hσc hτc (fun _ => hσu.trans hτu.symm)
  refine ⟨υ,hυ,hυc,?_⟩
  change (univ.filter fun i => υ i (Sum.inl (outWire h p false))).card = p
  simp_rw [hL]
  simpa using hσo

open Classical in
theorem pair_card :
    Fintype.card (Sectors.Tab (pairW h p q) (pairC h p q) (pairE h p q) × Fin 3) ≤ 63000 * r h := by
  have hp := system_card h p false
  have hq := system_card h q true
  have he := @Sectors.combine_card_le (SW h p false) (SC h p false) (SE h p false)
    (SW h q true) (SC h q true) (SE h q true) Unit _ _ _ _ _ _ _
  simp only [Fintype.card_unit] at he
  have hr := Nat.two_pow_pos h
  exact he.trans (by simp only [r] at *; omega)

/-- At every admissible radix r the exact p/q forcing graph has O(r) vertices,
degree four, two-vertex marks, and an integral realization at scale q. -/
theorem uniform_radix (hr : 4 ≤ r h) (hq : r h ≤ q) (hp : p ≤ q)
    (hsmall : q < (r h)^(r h)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      DegLE (joinAB G A B) 4 ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w A B = (p : ℝ) / q) ∧
      (∃ lam : IntColoring G 3 q, intEvent lam.w A B = p) ∧
      Fintype.card V ≤ 2100000 * r h := by
  classical
  let : DecidableEq (pairW h p q) := Classical.decEq _
  let : DecidableEq (pairC h p q) := Classical.decEq _
  let : DecidableEq (pairE h p q) := Classical.decEq _
  let Y := pairSystem h p q
  obtain ⟨σ,hσ,hc,hcount⟩ := pair_complete h p q hr hq hp hsmall
  obtain ⟨lam,hl⟩ := Sectors.transfer_int4 Y σ hσ hc
  have hq0 : 0 < q := by omega
  let μ : Fin q → ℝ := fun _ => 1 / q
  have hm : Y.Meets μ σ := by
    refine ⟨fun _ => by positivity,?_,fun k _ => hσ k,?_⟩
    · have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      simp [μ,hqr]
    · intro e
      simp only [μ,Finset.sum_const,nsmul_eq_mul]
      exact congrArg (fun n : ℕ => (n : ℝ) * (1 / (q : ℝ))) (hc e)
  have hchi := Sectors.graph4_chi Y hm
  have hmarks := Sectors.graph4_marks Y
  refine ⟨_,inferInstance,(fun a b => Sigma.instDecidableEqSigma a b),Sectors.graph4 Y,Sectors.markA4 Y,Sectors.markB4 Y (pairOut h p q),
    hchi,Sectors.graph4_degree Y,hmarks.1,(hmarks.2 _).1,(hmarks.2 _).2,
    Sectors.graph4_degree_join Y _,?_,⟨lam,(hl _).trans hcount⟩,?_⟩
  · intro f hf
    obtain ⟨Ω,_,μ',τ,hm',he⟩ := (Sectors.transfer_real4 Y
      (fun w => eventMass f.w (Sectors.markA4 Y) (Sectors.markB4 Y w))).1
      ⟨f,hf,fun _ => rfl⟩
    exact (he (pairOut h p q)).symm.trans (pair_sound h p q μ' τ hq0 hp hsmall hm')
  · have hc' := Sectors.card_chain_le Y
    have hp' : Fintype.card (Sectors.Vert (pairW h p q) (pairC h p q) (pairE h p q)) ≤ 63000 * r h := pair_card h p q
    change Fintype.card (PortChain.Vertex (Sectors.graph Y)) ≤ 2100000 * r h
    exact hc'.trans ((Nat.mul_le_mul_left 33 hp').trans (by omega))

end
end FracDenom.WalshCircuit.DigitBank
