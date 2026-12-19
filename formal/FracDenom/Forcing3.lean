/- Exact base-three forcing: rational events and the sharp Walsh subsequence.
   The uniform sharp size estimate for arbitrary reduced p/q is separate. -/
import FracDenom.SparseDegree
import FracDenom.ClauseSystem
import FracDenom.KeyProof
import FracDenom.Rational
import FracDenom.PortVeto
import FracDenom.OneEdge

open Finset
set_option maxHeartbeats 1000000
namespace FracDenom.Base3

def forceA (q : ℕ) (r : Fin 2) (_ : Fin 1) : ℤ := if r = 0 then q else -(q : ℤ)
def forceC (p : ℕ) (r : Fin 2) : ℤ := if r = 0 then p else -(p : ℤ)

lemma force_mem (p q : ℕ) (hq : 0 < q) (x : Fin 1 → ℝ) :
    Poly.Mem (forceA q) (forceC p) x ↔ x 0 = (p : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp [Poly.val,forceA,forceC] at h0 h1
    apply (eq_div_iff hqr.ne').2
    linarith
  · intro h r
    have he := (eq_div_iff hqr.ne').1 h
    fin_cases r <;> simp [Poly.val,forceA,forceC] <;> linarith

/-- Every rational in [0,1] is forced at base 3 and degree 4, and has an
integral realization at scale q. This uses the ordinary sparse bit compiler,
not the sharper Walsh digit-bank bound. -/
theorem exact_mass3_binary (p q : ℕ) (hq : 0 < q) (hp : p ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      DegLE (joinAB G A B) 4 ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w A B = (p : ℝ) / q) ∧
      (∃ lam : IntColoring G 3 q, intEvent lam.w A B = p) ∧
      Fintype.card V ≤ 33 * (12 + 6 * 1 + 20151 *
        ∑ r, (supportSize (forceA q) r + 1) * rowLength (forceA q) (forceC p) r) := by
  have hne : ∃ x, Poly.Mem (forceA q) (forceC p) x :=
    ⟨fun _ => (p : ℝ) / q, (force_mem p q hq _).2 rfl⟩
  have hbox : ∀ x, Poly.Mem (forceA q) (forceC p) x → ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro x hx i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [(force_mem p q hq x).1 hx]
    exact ⟨by positivity, (div_le_one (by exact_mod_cast hq : (0 : ℝ) < q)).2 (by exact_mod_cast hp)⟩
  obtain ⟨V,i1,i2,G,A,B,h,hd,ha,hb,hN⟩ := polytope3_sparse4 (forceA q) (forceC p) hne hbox
  refine ⟨V,i1,i2,G,A,B 0,h.chi,hd,ha,(hb 0).1,h.disj 0,(hb 0).2,?_,?_,hN⟩
  · intro f hf
    exact (force_mem p q hq _).1 ((h.real _).1 ⟨f,hf,fun _ => rfl⟩)
  · obtain ⟨lam,hlam⟩ := (h.int q hq (fun _ => (p : ℤ))).2 (by
      intro r; fin_cases r <;> simp [forceA,forceC,mul_comm])
    exact ⟨lam,by exact_mod_cast hlam 0⟩

/-- With the binary-size bound, the complete one-edge conclusion for any
positive denominator. This does not assert the sharp uniform size estimate. -/
theorem one_edge3_binary (q : ℕ) (hq : 0 < q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V)
      (x y : V), fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      DegLE (joinAB G A B) 4 ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w A B = 1 / q) ∧
      x ≠ y ∧ ¬ G.Adj x y ∧ DegLE (G ⊔ SimpleGraph.edge x y) 4 ∧
      3 < fracChromaticNumber (G ⊔ SimpleGraph.edge x y) ∧
      fracChromaticNumber (G ⊔ SimpleGraph.edge x y) ≤ 3 + 1 / q ∧
      (∀ a : ℤ, ∀ b : ℕ, 0 < b → fracChromaticNumber (G ⊔ SimpleGraph.edge x y) = a / b →
        q ≤ b) ∧
      Fintype.card V ≤ 33 * (12 + 6 * 1 + 20151 *
        ∑ r, (supportSize (forceA q) r + 1) * rowLength (forceA q) (forceC 1) r) := by
  obtain ⟨V,i1,i2,G,A,B,hchi,hd,ha,hb,hab,hjoin,hf,_,hN⟩ := exact_mass3_binary 1 q hq hq
  have hlt := lt_fracChromaticNumber_joinAB hab (fun f h => by rw [hf f (h.trans hchi)]; positivity)
  obtain ⟨f,hopt⟩ := exists_optimal G
  have hup := fracChromaticNumber_joinAB_le f hab
  rw [hf f (hopt.trans hchi),hopt,hchi] at hup
  have hlt' : 3 < fracChromaticNumber (joinAB G A B) := hchi ▸ hlt
  obtain ⟨H,x,y,hxy,hn,hGH,hHJ,hH,hcross⟩ := exists_one_edge (le_joinAB A B) (le_of_eq hchi) hlt'
  have hHchi : fracChromaticNumber H = 3 :=
    le_antisymm hH (hchi ▸ fracChromaticNumber_mono hGH)
  have hde := hjoin.mono hHJ
  have hHjoin : joinAB H A B ≤ joinAB G A B := by
    intro a b h
    rw [joinAB_adj] at h
    rcases h with h | h
    · exact hHJ ((show H ≤ H ⊔ SimpleGraph.edge x y from le_sup_left) h)
    · exact joinAB_adj.2 (Or.inr h)
  have hup' := (fracChromaticNumber_mono hHJ).trans hup
  refine ⟨V,i1,i2,H,A,B,x,y,hHchi,hde.mono le_sup_left,ha,hb,hab,hjoin.mono hHjoin,
    fun f hw => hf (f.ofLE hGH) hw,hxy,hn,hde,hcross,hup',?_,hN⟩
  intro a b hb he
  have hden := denom_ge (b := 3) (ε := 1 / (q : ℝ))
    (by exact_mod_cast hcross) (by exact_mod_cast hup') hb he
  rw [one_div_mul_eq_div,one_le_div (by exact_mod_cast hq : (0 : ℝ) < q)] at hden
  exact_mod_cast hden

end FracDenom.Base3

namespace FracDenom.WalshCircuit
open ClauseSystem

variable (h : ℕ)

noncomputable abbrev System3 := ClauseSystem.sys (circuit (h := h)).lit (outJ (h := h))
abbrev Obs3 : ClauseSystem.Wire (WV h) (WV h × Bool × Bool) (J h) := old .obs

lemma ind_sum_filter {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (b : Ω → Bool) :
    ∑ o, p o * ind (b o) = ∑ o ∈ univ.filter (fun o => b o = true), p o := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _
  cases b o <;> simp [ind]

theorem system3_forced {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (τ : Ω → ClauseSystem.Wire (WV h) (WV h × Bool × Bool) (J h) → Bool)
    (hm : (System3 h).Meets p τ) :
    ∑ o ∈ univ.filter (fun o => τ o (Obs3 h) = true), p o =
      1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by
  let σ : Ω → WV h → Bool := fun o v => τ o (old v)
  have hval : ∀ o, p o ≠ 0 → σ o = val (σ o) := fun o ho =>
    eq_val (ClauseSystem.sound _ _ _ (hm.ok o ho))
  have hq : ∀ j, ∑ o, p o * ind (σ o (outJ j)) = 1 / 2 := by
    intro j
    rw [ind_sum_filter]
    exact ClauseSystem.quota_sound _ _ hm j
  have hf := forced p σ hval hq
  unfold Ex at hf
  rw [ind_sum_filter] at hf
  exact hf

theorem system3_exists :
    ∃ (p : Ωt h → ℝ) (τ : Ωt h → ClauseSystem.Wire (WV h) (WV h × Bool × Bool) (J h) → Bool),
      (System3 h).Meets p τ := by
  obtain ⟨p,σ,h0,h1,hs,_,hq⟩ := trials_exist (h := h)
  refine ⟨p,fun o => ClauseSystem.extend _ _ (σ o) (hs o),ClauseSystem.complete _ _ p σ h0 h1 hs ?_⟩
  intro j
  rw [← ind_sum_filter]
  exact hq j

/-- The existing Walsh circuit has a degree-four realization at base three,
thanks to the CNF/half-quota compiler. -/
theorem sharp3 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      DegLE (joinAB G A B) 4 ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w A B =
        1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h))) ∧ Fintype.card V ≤ 1000000 * 2 ^ h ∧
      ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ DegLE (G ⊔ SimpleGraph.edge x y) 4 ∧
        3 < fracChromaticNumber (G ⊔ SimpleGraph.edge x y) ∧
        fracChromaticNumber (G ⊔ SimpleGraph.edge x y) ≤
          3 + 1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by
  let : DecidableEq (ClauseSystem.Wire (WV h) (WV h × Bool × Bool) (J h)) := Classical.decEq _
  let : DecidableEq (ClauseSystem.Triple (WV h × Bool × Bool) (J h)) := Classical.decEq _
  let Y := System3 h
  let G := Sectors.graph Y
  let H := PortChain.graph G
  let : DecidableEq (PortChain.Vertex G) := fun a b => Sigma.instDecidableEqSigma a b
  let a : Sectors.Vert (ClauseSystem.Wire (WV h) (WV h × Bool × Bool) (J h)) (ClauseSystem.Triple (WV h × Bool × Bool) (J h)) (J h) := (Sectors.anchor,0)
  let b : Sectors.Vert (ClauseSystem.Wire (WV h) (WV h × Bool × Bool) (J h)) (ClauseSystem.Triple (WV h × Bool × Bool) (J h)) (J h) := (Sectors.row (Sum.inl (Obs3 h)) false,1)
  have ht0 : ∀ u : Sectors.Vert (ClauseSystem.Wire (WV h) (WV h × Bool × Bool) (J h)) (ClauseSystem.Triple (WV h × Bool × Bool) (J h)) (J h), Sectors.tri u 0 = u := Sectors.tri_zero
  have ht : ∀ u x y, x ≠ y → G.Adj (Sectors.tri u x) (Sectors.tri u y) := Sectors.tri_adj Y
  have hn (u) : ∃ w, G.Adj u w := ⟨Sectors.tri u 1, by simpa only [ht0] using ht u 0 1 (by decide)⟩
  obtain ⟨p,τ,hm⟩ := system3_exists h
  let x := fun w => ∑ o ∈ univ.filter (fun o => τ o w = true), p o
  obtain ⟨f,hf,_⟩ := (Sectors.transfer_real Y x).2 ⟨_,inferInstance,p,τ,hm,fun _ => rfl⟩
  have hG : fracChromaticNumber G = 3 := Sectors.chi_eq Y hm
  have hab : a ≠ b := by simp [a,b]
  have hchi := PortChain.chi_eq G _ ht0 ht a hG
  have hforced : ∀ f' : FracColoring H, f'.weight = 3 →
      eventMass f'.w (PortChain.mark G a) (PortChain.mark G b) =
        1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by
    intro f' hf'
    let g := PortChain.projectFrac G f' hf'
    obtain ⟨Ω,_,p',τ',hm',he⟩ := (Sectors.transfer_real Y
      (fun w => eventMass g.w Sectors.markA (Sectors.markB w))).1
      ⟨g,PortChain.projectFrac_weight G f' hf',fun _ => rfl⟩
    have hmass := system3_forced h p' τ' hm'
    rw [he (Obs3 h)] at hmass
    rw [← PortChain.projectFrac_event G f' hf' a b]
    simpa [g,a,b,TableSystem.mark] using hmass
  refine ⟨_,inferInstance,(fun a b => Sigma.instDecidableEqSigma a b),H,
    PortChain.mark G a,PortChain.mark G b,hchi,
    PortChain.degree G,PortChain.mark_card G a (hn a),PortChain.mark_card G b (hn b),
    PortChain.mark_disjoint G hab,PortChain.degree_join G hab,hforced,?_,?_⟩
  · refine (Sectors.card_chain_le Y).trans ?_
    have hv := card_le (h := h)
    have hr : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    simp only [Sectors.Vert, Sectors.Tab, Sectors.Wire, ClauseSystem.Wire, ClauseSystem.Triple,
      J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Fintype.card_bool, Fintype.card_option] at *
    have ha : Fintype.card (A h) = 2 ^ h := by simp [A]
    rw [ha]
    omega
  · have he := PortChain.single_edge_veto G hab hchi (by positivity : 0 < 1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h))) hforced
    exact ⟨PortChain.root G a 0,PortChain.root G b 0,
      fun h => hab (congrArg Sigma.fst h),he⟩

/-- Sharp-scale base-three one-edge rise with degree four on both sides. -/
theorem one_edge3 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Fintype.card V ≤ 1000000 * 2 ^ h ∧ fracChromaticNumber G = 3 ∧ DegLE G 4 ∧
      x ≠ y ∧ ¬ G.Adj x y ∧ DegLE (G ⊔ SimpleGraph.edge x y) 4 ∧
      3 < fracChromaticNumber (G ⊔ SimpleGraph.edge x y) ∧
      fracChromaticNumber (G ⊔ SimpleGraph.edge x y) ≤
        3 + 1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by
  obtain ⟨V,i1,i2,G,A,B,hchi,hd,_,_,_,_,_,hN,x,y,hxy,he⟩ := sharp3 h
  exact ⟨V,i1,i2,G,x,y,hN,hchi,hd,hxy,he⟩


end FracDenom.WalshCircuit
