/-
Finiteness and attainment. For the two endpoints we may use a
single denominator bounded by the product of their two bounds.
-/
import FracDenom.TableEnds
import FracDenom.BalanceSlice

open SimpleGraph Finset
namespace FracDenom.Tree
open Balance

variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} {a b : V}

theorem finite_small (G : SimpleGraph V) (t : ℕ) (J : I → Finset V → Prop) :
    (events J '' {g | Small G t g}).Finite := by
  classical
  let L := limit t (Fintype.card V)
  let U := ⌈(L:ℝ)*fracChromaticNumber G⌉₊
  let D := Fin (L+1) × (Finset V → Fin (U+1))
  let F (x : D) (i : I) : ℝ := ∑ S ∈ univ.filter (J i), ((x.2 S).val:ℝ)/x.1.val
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨g,⟨hg,q,hq,hb,hc⟩,rfl⟩
  have hl : q ≤ L := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans hb
  choose u hu using hc
  have hv (S : Finset V) : u S ≤ U := by
    suffices ((u S):ℝ) ≤ U by exact_mod_cast this
    rw [← hu]
    exact (mul_le_mul (by exact_mod_cast hl) ((w_le_weight g S).trans_eq hg)
      (g.nonneg _) (Nat.cast_nonneg L)).trans (Nat.le_ceil _)
  refine ⟨(⟨q,Nat.lt_succ_of_le hl⟩,fun S => ⟨_,Nat.lt_succ_of_le (hv S)⟩),?_⟩
  funext i
  apply sum_congr rfl
  intro S _
  change ((u S):ℝ)/q = g.w S
  rw [← hu,mul_div_cancel_left₀ _ (by positivity)]

theorem compact [Nonempty V] {H : SimpleGraph V} {J : I → Finset V → Prop}
    (h : TreewidthLE H t) (e : G ≤ H) (l : Local H J) : IsCompact (image G J) := by
  rw [hull h e l]
  exact (finite_small G t J).isCompact_convexHull ℝ

theorem pair_range (h : TreewidthLE (G ⊔ edge a b) t) :
    ∃ u v, End G a b u ∧ End G a b v ∧ u ≤ v ∧
      ∀ z, Mass G a b (fracChromaticNumber G) z ↔ u ≤ z ∧ z ≤ v := by
  have : Nonempty V := ⟨a⟩
  have hc := compact h le_sup_left (pair_local G a b)
  obtain ⟨f,hf⟩ := exists_optimal G
  have hn : (image G (pair a b)).Nonempty := ⟨_,f,hf,rfl⟩
  obtain ⟨_,⟨g,hg,rfl⟩,h₁⟩ := hc.exists_isMinOn hn (continuous_apply ()).continuousOn
  obtain ⟨_,⟨l,hl,rfl⟩,h₂⟩ := hc.exists_isMaxOn hn (continuous_apply ()).continuousOn
  have lo (u : FracColoring G) (hu : u.weight = fracChromaticNumber G) :
      eventMass g.w {a} {b} ≤ eventMass u.w {a} {b} := by
    rw [← pair_eq a b g (),← pair_eq a b u ()]
    exact h₁ ⟨u,hu,rfl⟩
  have hi (u : FracColoring G) (hu : u.weight = fracChromaticNumber G) :
      eventMass u.w {a} {b} ≤ eventMass l.w {a} {b} := by
    rw [← pair_eq a b u (),← pair_eq a b l ()]
    exact h₂ ⟨u,hu,rfl⟩
  have left : Mass G a b (fracChromaticNumber G) (eventMass g.w {a} {b}) := ⟨g,hg,rfl⟩
  have right : Mass G a b (fracChromaticNumber G) (eventMass l.w {a} {b}) := ⟨l,hl,rfl⟩
  refine ⟨_,_,⟨left,.inl lo⟩,⟨right,.inr hi⟩,lo l hl,fun z => ⟨?_,fun h =>
    left.between right h.1 h.2⟩⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨lo u hu,hi u hu⟩

end FracDenom.Tree
