/-
Uniform superexponentially small edge increases at a prescribed positive
compulsory mass. In particular the common event can have mass exactly one.
-/
import FracDenom.VetoRange
import FracDenom.ScaleArithmetic

open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FracDenom.Direct
open Base3 Sectors WalshCircuit.DigitBank
variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SimpleGraph V} {a v : V} {p q L N : ℕ}

lemma mapped_mass (e : V ↪ U) (f : FracColoring (G.map e)) (a v : V) :
    eventMass (pullColoring G e f).w {a} {v} = eventMass f.w {e a} {e v} := by
  apply ColoringTransport.event_push
  intro I _
  simp [MeetsBoth,Finset.Nonempty]

theorem scale_forcing (p q h : ℕ) (hq : 0 < q) (hp : p ≤ q) (hr : 4 ≤ r h) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x y : U),
      RangeForces H x y p q ((r h)^(r h-1)) ∧
      (Fintype.card U : ℝ) ≤ 175392000 * forcingSize q + 1188000 * r h := by
  classical
  obtain ⟨W,C,E,i,j,k,Y,w,hpin,hn⟩ := pinned p q hq hp
  obtain ⟨σ,hσ,-⟩ := hpin.exact
  have hne : Image Y (mass (fun _ : Fin q => 1 / (q : ℝ)) σ) :=
    ⟨Fin q,inferInstance,_,σ,batch_uniform hσ hq,fun _ => rfl⟩
  have hl : r h ^ (r h - 1) < r h ^ r h := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨U,e,d,H,x,y,hH,hN⟩ := horizon_at Y hne h hr hl
  refine ⟨U,e,d,H,x,y w,hpin.lift hq hH,?_⟩
  have he : 410 + 1390 * Fintype.card W + 99 * Fintype.card C ≤
      232 * Fintype.card (Tab W C E × Fin 3) := by
    simp only [Tab,Wire,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
      Fintype.card_fin,Fintype.card_bool]
    omega
  have hc : (Fintype.card U : ℝ) ≤ 232 * (Fintype.card (Tab W C E × Fin 3) : ℝ) +
      1188000 * (r h : ℝ) := by exact_mod_cast hN.trans (Nat.add_le_add_right he _)
  linarith

theorem with_order (p q N : ℕ) (hq : 0 < q) (hp : p ≤ q)
    (hN : (4 * 2400000)^2 ≤ N) (hfit : 350784000 * forcingSize q ≤ (N : ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V) (L : ℕ),
      RangeForces G x y p q L ∧ Fintype.card V ≤ N ∧ 0 < L ∧
      (N : ℝ) * Real.log N / 19200000 ≤ Real.log L := by
  obtain ⟨h,hl,hu⟩ := scale_aff 2400000 0 N (by decide) (by norm_num at *; omega)
  simp only [add_zero] at hl hu
  have hr : 4 ≤ r h := by unfold r; norm_num at hN; omega
  obtain ⟨V,j,k,G,x,y,hG,hcard⟩ := scale_forcing p q h hq hp hr
  have hrr : (2400000 : ℝ) * (r h : ℝ) ≤ N := by exact_mod_cast hl
  have hh : (Fintype.card V : ℝ) ≤ N := by linarith
  refine ⟨V,j,k,G,x,y,_,hG,by exact_mod_cast hh,pow_pos (by omega) _,?_⟩
  push_cast
  simpa only [r,Nat.cast_pow,Nat.cast_ofNat,show (8:ℝ) * 2400000 = 19200000 by norm_num] using
    log_predecessor (C := 2400000) (by norm_num) hN hu


/-- The logarithmic denominator bound and the upper bound on the
increase concern the very same pair whose mass is prescribed. -/
structure SmallRise (G : SimpleGraph V) (a v : V) (x t : ℝ) : Prop where
  distinct : a ≠ v
  missing : ¬ G.Adj a v
  chi : fracChromaticNumber G = 3
  degree : DegLE (G ⊔ edge a v) 4
  forced : ∀ f : FracColoring G, f.weight = 3 → eventMass f.w {a} {v} = x
  positive : 0 < fracChromaticNumber (G ⊔ edge a v) - 3
  upper : fracChromaticNumber (G ⊔ edge a v) - 3 ≤ Real.exp (-t)
  denom : ∀ c : ℤ, ∀ d : ℕ, 0 < d → fracChromaticNumber (G ⊔ edge a v) = c / d →
    t ≤ Real.log d

theorem RangeForces.pad (h : RangeForces G a v p q L) (e : V ↪ U)
    (hq : 0 < q) (hp : 0 < p) (hL : 0 < L) {t : ℝ} (ht : t ≤ Real.log L) :
    SmallRise (G.map e) (e a) (e v) ((p : ℝ)/q) t := by
  obtain ⟨hna,hlt,hu,hd⟩ := h.veto hq hp hL
  have he : fracChromaticNumber (G.map e ⊔ edge (e a) (e v)) =
      fracChromaticNumber (G ⊔ edge a v) := by
    rw [← map_sup_edge G e h.distinct]
    exact fracChromaticNumber_map _ _ (by linarith)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨e.injective.ne h.distinct,?_,?_,?_,fun f hf => ?_,?_,?_,fun c d hd' hc => ?_⟩
  · intro ha
    obtain ⟨x,y,hxy,hx,hy⟩ := (SimpleGraph.map_adj e G _ _).mp ha
    exact hna ((e.injective hx) ▸ (e.injective hy) ▸ hxy)
  · rw [fracChromaticNumber_map _ _ (by rw [h.chi]; norm_num),h.chi]
  · rw [← map_sup_edge G e h.distinct]; exact h.joined.map e
  · rw [← mapped_mass e f]; exact h.mass _ ((pullColoring_weight G e f).trans hf)
  · linarith
  · have hb := inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le hLr).mp ht)
    rw [Real.exp_neg]
    rw [one_div] at hu
    linarith
  · exact ht.trans (Real.log_le_log hLr (by exact_mod_cast hd c d hd' (he.symm.trans hc)))

theorem prescribed_rise (p q N : ℕ) (hp : 0 < p) (hpq : p ≤ q)
    (hN : (4 * 2400000)^2 ≤ N) (hfit : 350784000 * forcingSize q ≤ (N : ℝ)) :
    ∃ (G : SimpleGraph (Fin N)) (a v : Fin N),
      SmallRise G a v ((p : ℝ)/q) (N * Real.log N / 19200000) := by
  have hq := hp.trans_le hpq
  obtain ⟨V,j,k,G,x,y,L,h,hcard,hL,ht⟩ := with_order p q N hq hpq hN hfit
  let e : V ↪ Fin N := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  exact ⟨G.map e,_,_,h.pad e hq hp hL ht⟩

/-- Theorem A with compulsory mass one. -/
theorem unit_rise (N : ℕ) (hN : (4 * 2400000)^2 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a v : Fin N),
      SmallRise G a v 1 (N * Real.log N / 19200000) := by
  have hl : Real.log 2 ≤ Real.log (2 + Real.log 2) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))
  have hp : 0 < Real.log (2 + Real.log 2) :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hl
  have hb : forcingSize 1 ≤ 2 := by
    norm_num [forcingSize]
    linarith [(div_le_one hp).mpr hl]
  have hfit : 350784000 * forcingSize 1 ≤ (N : ℝ) := by
    have hnr : (4 * 2400000 : ℝ)^2 ≤ N := by exact_mod_cast hN
    linarith
  simpa using prescribed_rise 1 1 N (by decide) le_rfl hN hfit

end FracDenom.Direct
