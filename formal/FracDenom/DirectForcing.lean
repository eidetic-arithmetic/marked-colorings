/-
Exact forcing with singleton marks. The Walsh graph before the veto is already
the promised graph, including its full integral scale spectrum.
-/
import FracDenom.ForcingScale
import FracDenom.DirectPolytope

open Finset SimpleGraph
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace FracDenom

/-- Repeat each class k times. -/
def IntColoring.replicate {U : Type} [Fintype U] [DecidableEq U] {G : SimpleGraph U}
    {b s : ℕ} (l : IntColoring G b s) (k : ℕ) : IntColoring G b (s*k) where
  w I := l.w I * k
  indep I hI := l.indep I (fun h => hI (by rw [h,zero_mul]))
  total := by rw [← Finset.sum_mul,l.total,mul_assoc]
  cover v := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (l.cover v)

namespace Direct
open Base3 WalshCircuit.DigitBank
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V} {p q : ℕ}

structure Forces (G : SimpleGraph V) (a b : V) (p q : ℕ) : Prop where
  chi : fracChromaticNumber G = 3
  degree : DegLE G 4
  connected : G.Connected
  triangles : ∀ v, TriangleAt G v
  left : (G.neighborSet a).ncard = 2
  right : (G.neighborSet b).ncard = 2
  distinct : a ≠ b
  joined : DegLE (G ⊔ edge a b) 4
  mass : ∀ f : FracColoring G, f.weight = 3 → eventMass f.w {a} {b} = (p : ℝ) / q
  integral : ∃ l : IntColoring G 3 q, intEvent l.w {a} {b} = p

/-- The compulsory mass gives an exact divisibility test on the same graph. -/
theorem Forces.scales (h : Forces G a b p q) (hq : 0 < q) (hcop : p.Coprime q)
    (s : ℕ) : Nonempty (IntColoring G 3 s) ↔ q ∣ s := by
  constructor
  · rintro ⟨l⟩
    by_cases hs : s = 0
    · rw [hs]; exact dvd_zero _
    have hs' := Nat.pos_of_ne_zero hs
    have he := h.mass (IntColoring.toFrac hs' l) (by rw [IntColoring.toFrac_weight]; norm_num)
    rw [IntColoring.toFrac_event,div_eq_div_iff (by positivity) (by positivity)] at he
    have hn : intEvent l.w {a} {b} * q = p * s := by exact_mod_cast he
    exact hcop.symm.dvd_of_dvd_mul_left (by rw [← hn]; exact dvd_mul_left _ _)
  · rintro ⟨k,rfl⟩
    obtain ⟨l,-⟩ := h.integral
    exact ⟨l.replicate k⟩

/-- Veto the actual marked pair. Any denominator is at least q/p. -/
theorem Forces.veto (h : Forces G a b p q) (hq : 0 < q) (hp : 0 < p) :
    ¬ G.Adj a b ∧ 3 < fracChromaticNumber (G ⊔ edge a b) ∧
    fracChromaticNumber (G ⊔ edge a b) ≤ 3 + (p : ℝ) / q ∧
    ∀ c : ℤ, ∀ d : ℕ, 0 < d → fracChromaticNumber (G ⊔ edge a b) = c / d → q ≤ p * d := by
  have hd : Disjoint ({a} : Finset V) {b} := by simpa using h.distinct
  have hlt := lt_fracChromaticNumber_joinAB hd (G := G)
    (fun f hf => by rw [h.mass f (hf.trans h.chi)]; positivity)
  rw [PortChain.singleton_join_eq,h.chi] at hlt
  have hna : ¬ G.Adj a b := by
    intro ha
    have he : edge a b ≤ G := (edge_le_iff _).2 (Or.inr ha)
    rw [sup_eq_left.2 he,h.chi] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨f,hf⟩ := exists_optimal G
  have hu := fracChromaticNumber_joinAB_le f hd
  rw [PortChain.singleton_join_eq,h.mass f (hf.trans h.chi),hf,h.chi] at hu
  refine ⟨hna,hlt,hu,fun c d hd' he => ?_⟩
  have hden := denom_ge (b := 3) (ε := (p : ℝ) / q)
    (by exact_mod_cast hlt) (by exact_mod_cast hu) hd' he
  rw [div_mul_eq_mul_div,one_le_div (by exact_mod_cast hq : (0 : ℝ) < q)] at hden
  exact_mod_cast hden

/-- Read a forced value of a trial system at a designated wire. -/
theorem forces_of_sys {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C]
    [DecidableEq C] [Fintype E] [DecidableEq E] (Y : Sectors.Sys W C E) (out : W)
    (hq : 0 < q) (σ : Fin q → W → Bool) (hok : ∀ k, Y.Ok (σ k))
    (hc : ∀ e, (univ.filter fun k => σ k (Y.eqn e).1 = true).card =
      (univ.filter fun k => σ k (Y.eqn e).2 = true).card)
    (ht : (univ.filter fun k => σ k out = true).card = p)
    (hs : ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (τ : Ω → W → Bool), Y.Meets μ τ →
      ∑ o ∈ univ.filter (fun o => τ o out = true), μ o = (p : ℝ) / q) :
    Forces (graph4 Y) (a4 Y) (b4 Y out) p q := by
  obtain ⟨l,hl⟩ := transfer_int4 Y σ hok hc
  obtain ⟨hd,ha,hb⟩ := graph4_degrees Y
  obtain ⟨hne,hb',hj⟩ := hb out
  rw [PortChain.singleton_join_eq] at hj
  refine ⟨le_antisymm ?_ (PortChain.chi_ge _ alpha (has_neighbor Y _)),hd,graph4_connected Y,graph4_triangles Y,
    ha,hb',hne,hj,?_,
    l,(hl out).trans ht⟩
  · have hu := fracChromaticNumber_le (IntColoring.toFrac hq l)
    rw [IntColoring.toFrac_weight] at hu; exact_mod_cast hu
  · intro f hf
    obtain ⟨Ω,_,μ,τ,hm,he⟩ := (transfer_real4 Y
      (fun w => eventMass f.w {a4 Y} {b4 Y w})).1 ⟨f,hf,fun _ => rfl⟩
    exact (he out).symm.trans (hs Ω μ τ hm)

theorem card_le_old {W C E : Type} [Fintype W] [Fintype C] [Fintype E] :
    Fintype.card (Direct.V W C) ≤ Fintype.card (Sectors.Vert W C E) := by
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_empty]
  gcongr
  omega

theorem radix (h p q : ℕ) (hr : 4 ≤ r h) (hq : r h ≤ q) (hp : p ≤ q)
    (hsmall : q < (r h)^(r h)) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x y : U),
      Forces H x y p q ∧ Fintype.card U ≤ 2100000 * r h := by
  classical
  let : DecidableEq (pairW h p q) := Classical.decEq _
  let : DecidableEq (pairC h p q) := Classical.decEq _
  let : DecidableEq (pairE h p q) := Classical.decEq _
  let Y := pairSystem h p q
  obtain ⟨σ,hσ,hc,hcount⟩ := pair_complete h p q hr hq hp hsmall
  have hq0 : 0 < q := by omega
  have hm := forces_of_sys Y (pairOut h p q) hq0 σ hσ hc hcount
    (fun Ω _ μ τ => pair_sound h p q μ τ hq0 hp hsmall)
  have hold : Fintype.card (Sectors.Vert (pairW h p q) (pairC h p q) (pairE h p q)) ≤
      63000 * r h := pair_card h p q
  refine ⟨_,_,_,_,_,_,hm,(card_factor Y).trans ?_⟩
  exact (Nat.mul_le_mul_left 33 (card_le_old.trans hold)).trans (by omega)

theorem binary (p q : ℕ) (hq : 0 < q) (hp : p ≤ q) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x y : U),
      Forces H x y p q ∧ Fintype.card U ≤ binaryCost p q := by
  have hne : ∃ x, Poly.Mem (forceA q) (forceC p) x :=
    ⟨fun _ => (p : ℝ) / q, (force_mem p q hq _).2 rfl⟩
  have hbox : ∀ x, Poly.Mem (forceA q) (forceC p) x → ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro x hx i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [(force_mem p q hq x).1 hx]
    exact ⟨by positivity, (div_le_one (by exact_mod_cast hq : (0 : ℝ) < q)).2 (by exact_mod_cast hp)⟩
  obtain ⟨U,i1,i2,H,x,y,h,hN⟩ := polytope3_sparse4 (forceA q) (forceC p) hne hbox
  refine ⟨U,i1,i2,H,x,y 0,⟨h.exact.chi,h.degree,h.connected,h.triangles,h.left,h.right 0,?_,?_,?_,?_⟩,hN⟩
  · simpa using h.exact.disj 0
  · rw [← PortChain.singleton_join_eq]; exact h.joined 0
  · intro f hf
    exact (force_mem p q hq _).1 ((h.exact.real _).1 ⟨f,hf,fun _ => rfl⟩)
  · obtain ⟨lam,hlam⟩ := (h.exact.int q hq (fun _ => (p : ℤ))).2 (by
      intro r; fin_cases r <;> simp [forceA,forceC,mul_comm])
    exact ⟨lam,by exact_mod_cast hlam 0⟩

/-- **Theorem A′** with an integral witness at the stated denominator and both
marked vertices of degree two. See also Forces.veto and Forces.scales. -/
theorem exact_mass3 (p q : ℕ) (hq : 0 < q) (hp : p ≤ q) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x y : U),
      Forces H x y p q ∧ (Fintype.card U : ℝ) ≤ uniformConstant * forcingSize q := by
  by_cases hlarge : 4 ≤ q
  · obtain ⟨h,hr,hrq,hsmall,hlog⟩ := exists_radix q hlarge
    obtain ⟨U,i1,i2,H,x,y,hF,hN⟩ := radix h p q hr hrq hp hsmall
    refine ⟨U,i1,i2,H,x,y,hF,?_⟩
    have hNr : (Fintype.card U : ℝ) ≤ 2100000 * ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hN
    have hC : (25200000 : ℝ) ≤ uniformConstant := by
      exact_mod_cast (show 25200000 ≤ uniformConstant from Nat.le_add_right 25200000 _)
    have hh := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2100000)
    have hh' := mul_le_mul_of_nonneg_right hC
      (show 0 ≤ forcingSize q from (by have := forcingSize_ge_one q; linarith))
    linarith
  · obtain ⟨U,i1,i2,H,x,y,hF,hN⟩ := binary p q hq hp
    refine ⟨U,i1,i2,H,x,y,hF,?_⟩
    have hN' : Fintype.card U ≤ uniformConstant :=
      hN.trans (binaryCost_small (by omega) (by omega))
    have hNr : (Fintype.card U : ℝ) ≤ uniformConstant := by exact_mod_cast hN'
    exact hNr.trans (by nlinarith [forcingSize_ge_one q,
      show (0 : ℝ) ≤ uniformConstant by positivity])

end Direct
end FracDenom
