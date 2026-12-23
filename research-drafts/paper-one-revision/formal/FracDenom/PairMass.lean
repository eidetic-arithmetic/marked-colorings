/-
The convex hull loses exactly the arithmetic information.
Tightness at the two marks permits trimming all other lists.
-/
import FracDenom.PairHost

open SimpleGraph Finset
namespace FracDenom.PairTable
open Balance FixedTrim LPBasis

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {m z : ℕ} {D : Table}

def values (D : Table) : Set ℝ :=
  {r | ∃ m z : ℕ, 0 < m ∧ z ≤ 3*m ∧ D m z ∧ r = (z:ℝ)/(3*m)}

theorem entry.mass (g : entry G a b m z) (e : 0 < m) :
    Mass G a b (8/3) ((z:ℝ)/(3*m)) := by
  obtain ⟨F,p⟩ := g
  refine ⟨F.fractional (by omega),?_,?_⟩
  · rw [F.fractional_weight,Fintype.card_fin]
    push_cast
    field_simp
  rw [F.fractional_event,p]
  push_cast
  rfl

theorem mixes (a b : V) (D : Table) :
    Mixtures (fun w => eventMass w {a} {b} ∈ convexHull ℝ (values D)) := by
  intro x y f g u v hu hv e
  have t := convex_convexHull ℝ (values D) f g hu hv e
  unfold eventMass at *
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact t

theorem Shows.mass (h : Shows G a b D) :
    {z | Mass G a b (8/3) z} = convexHull ℝ (values D) := by
  apply Set.Subset.antisymm
  · rintro z ⟨f,hf,rfl⟩
    obtain ⟨ha,hb⟩ := h.tight f hf
    have hh : f.weight = (↑(8:ℕ):ℝ)/(↑(3:ℕ):ℝ) := by norm_num [hf]
    apply f.induction_at_weight (by decide) hh (mixes a b D)
    intro g H _ q hq _ hc
    have hn : ((3*q:ℕ):ℝ)*g.weight = ((8*q:ℕ):ℝ) := by
      rw [H.same,hf]; push_cast; ring
    obtain ⟨J,C,hJ,hl,hs,ht,he⟩ := cleared_list hc hn
    choose B hB hd using fun v => exists_subset_card_eq (hl v)
    let F : Fold G (Fin (8*q)) (3*q) := ⟨B,hd,fun _ _ e => (hs e).mono (hB _) (hB _)⟩
    have same (v : V) (hv : f.TightAt v) : F.colors v = C v :=
      eq_of_subset_of_card_le (hB v) ((ht v (H.tight v hv)).trans_le (hd v).ge)
    have e := count_histogram hJ he a b
    rw [← same a ha,← same b hb] at e
    have g := (PairTable.Named.iff h.names).mp (show entry G a b q (F.joint a b) from ⟨F,rfl⟩)
    refine subset_convexHull ℝ _ ⟨q,_,hq,g.1,g.2,?_⟩
    rw [eq_div_iff (by positivity),mul_comm]
    push_cast at e
    exact e
  apply convexHull_min
  · rintro x ⟨m,z,p,l,t,rfl⟩
    exact ((PairTable.Named.iff h.names).mpr ⟨l,t⟩).mass p
  rw [convex_iff_ordConnected]
  exact ⟨fun {_} x {_} y _ g => Mass.between x y g.1 g.2⟩

end FracDenom.PairTable
