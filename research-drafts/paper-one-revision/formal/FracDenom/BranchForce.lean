/-
An attained marked count fixes the entire real weight slice at
three. Closing its switch gives a one-edge rise and a large denominator.
-/
import FracDenom.BranchCost
import FracDenom.FixedSlice
import FracDenom.PortVeto

open Finset SimpleGraph
namespace FracDenom.Branch

variable {V W : Type} [Fintype V] [DecidableEq V] {g d u v s : ℕ}
    {G : SimpleGraph V} {x y : V}

/-- A switch carrying the ratio u/v, attained at fold v. -/
structure Fixed (G : SimpleGraph V) (x y : V) (u v d g : ℕ) : Prop where
  distinct : x ≠ y
  missing : ¬ G.Adj x y
  connected : G.Connected
  degree : DegLE (G ⊔ edge x y) d
  wide : g ≤ (G ⊔ edge x y).egirth
  lower : 3 ≤ fracChromaticNumber G
  hit : HasFold G v (3*v)
  count : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, Fintype.card Ω = 3*s →
    ∀ f : Fold G Ω s, v*f.joint x y = u*s

namespace Fixed
variable (h : Fixed G x y u v d g)

include h

theorem price (hv : 0 < v) : fracChromaticNumber G = 3 := by
  refine le_antisymm ((h.hit.ratio hv).trans_eq ?_) h.lower
  push_cast
  field_simp

theorem spectrum (hc : Nat.Coprime u v) :
    HasFold G s (3*s) ↔ v ∣ s := by
  classical
  constructor
  · rintro ⟨Ω,i,he,⟨f⟩⟩
    exact hc.symm.dvd_of_dvd_mul_left ⟨_,(h.count he f).symm⟩
  · rintro ⟨t,rfl⟩
    simpa only [mul_left_comm 3 t,mul_comm v t] using h.hit.mul t

theorem event (hv : 0 < v) (f : FracColoring G) (hf : f.weight = 3) :
    eventMass f.w {x} {y} = (u:ℝ)/v := by
  have he : FixedTrim.Forced G x y (3*v) v u := by
    intro t _ l
    have ht := h.count (by rw [Fintype.card_fin,mul_assoc]) l
    exact Nat.eq_of_mul_eq_mul_left hv (ht.trans (by ring))
  exact he.event h.distinct hv f (by rw [hf]; push_cast; field_simp)

theorem rise (hv : 0 < v) (hu : 0 < u) :
    3 < fracChromaticNumber (G ⊔ edge x y) ∧
    fracChromaticNumber (G ⊔ edge x y) ≤ 3 + (u:ℝ)/v ∧
    ∀ a : ℤ, ∀ b : ℕ, 0 < b → fracChromaticNumber (G ⊔ edge x y) = a/b → v ≤ u*b := by
  have hd : Disjoint ({x} : Finset V) {y} := by simpa using h.distinct
  have hl := lt_fracChromaticNumber_joinAB hd (G := G)
    (fun f hf => by rw [h.event hv f (hf.trans (h.price hv))]; positivity)
  rw [PortChain.singleton_join_eq,h.price hv] at hl
  obtain ⟨f,hf⟩ := exists_optimal G
  have hr := fracChromaticNumber_joinAB_le f hd
  rw [PortChain.singleton_join_eq,h.event hv f (hf.trans (h.price hv)),hf,h.price hv] at hr
  refine ⟨hl,hr,fun a b hb he => ?_⟩
  have hm := denom_ge (b := 3) (ε := (u:ℝ)/v) (by exact_mod_cast hl) (by exact_mod_cast hr) hb he
  rw [div_mul_eq_mul_div,one_le_div (by positivity : (0:ℝ) < v)] at hm
  exact_mod_cast hm

end Fixed

theorem Panel.Realizes.force {P : Panel W V} {R : Rule W} (h : P.Realizes R d g)
    (w : W) (ha : ∃ σ, R v σ)
    (hf : ∀ s σ, R s σ → v*(univ.filter fun i => σ i w = true).card = u*s) :
    Fixed (P.graph ∅) (P.left w) (P.right w) u v d g := by
  refine ⟨h.apart w,fun e => (h.marked ∅ w).mp e,h.connected ∅,?_,?_,h.lower ∅,?_,?_⟩
  · rw [← h.toggle]
    exact h.degree _
  · rw [← h.toggle]
    exact h.wide _
  · obtain ⟨σ,hσ⟩ := ha
    obtain ⟨f,_⟩ := h.complete (A := ∅) σ hσ (by simp [Silent])
    exact ⟨_,inferInstance,by simp [mul_comm],⟨f⟩⟩
  · intro Ω _ _ s hn f
    obtain ⟨σ,hs,_,he⟩ := h.sound hn f
    rw [he.read]
    exact hf s σ hs

end FracDenom.Branch
