/-
Any family of events supported on cliques of a spanning supergraph.
The edges of that supergraph are used only to find suitable bags.
-/
import FracDenom.TableHull

open SimpleGraph Finset
namespace FracDenom.Tree
open LPBasis

variable {V I : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {t : ℕ} {B : V → Finset V} {rk : V → ℕ} {par : V → V} {r : V}
    {J : I → Finset V → Prop}

def Local (H : SimpleGraph V) (J : I → Finset V → Prop) :=
  ∀ i, ∃ C : Finset V, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → H.Adj a b) ∧
    ∀ S, J i S ↔ J i (S ∩ C)

theorem Local.bags (h : Local H J) (p : Plan H t B rk par r) :
    ∀ i, ∃ v, ∀ S, J i S ↔ J i (S ∩ B v) := by
  intro i
  obtain ⟨C,hC,e⟩ := h i
  have hh : ∃ v, C ⊆ B v := by
    by_cases h : C.Nonempty
    · obtain ⟨v,hv,hm⟩ := C.exists_max_image rk h
      refine ⟨v,fun a ha => ?_⟩
      rcases lt_or_eq_of_le (hm a ha) with he|he
      · exact p.elim.adj a (mem_univ _) v (mem_univ _)
          (hC a ha v hv (ne_of_apply_ne rk he.ne)) he
      rw [p.elim.inj _ (mem_univ _) _ (mem_univ _) he]
      exact p.elim.mem v (mem_univ _)
    exact ⟨r,fun a ha => (h ⟨a,ha⟩).elim⟩
  obtain ⟨v,hv⟩ := hh
  exact ⟨v,fun S => (e S).trans ((by
    rw [inter_assoc,inter_eq_right.mpr hv] : J i (S ∩ C) ↔ J i (S ∩ B v ∩ C)).trans
      (e _).symm)⟩

noncomputable def image (G : SimpleGraph V) (J : I → Finset V → Prop) :=
  events J '' {f : FracColoring G | f.weight = fracChromaticNumber G}

theorem convex_image (G : SimpleGraph V) (J : I → Finset V → Prop) :
    Convex ℝ (image G J) := by
  classical
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ u v hu hv h
  change f.weight = fracChromaticNumber G at hf
  change g.weight = fracChromaticNumber G at hg
  let F : FracColoring G :=
    { w := fun S => u*f.w S + v*g.w S
      nonneg := fun S => add_nonneg (mul_nonneg hu (f.nonneg S)) (mul_nonneg hv (g.nonneg S))
      indep := fun S hS => by rw [f.indep S hS,g.indep S hS]; ring
      cover := fun a => by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        linarith [mul_le_mul_of_nonneg_left (f.cover a) hu,mul_le_mul_of_nonneg_left (g.cover a) hv] }
  refine ⟨F,?_,?_⟩
  · change (∑ S, (u*f.w S+v*g.w S)) = fracChromaticNumber G
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change u*f.weight+v*g.weight = _
    rw [hf,hg,← add_mul,h,one_mul]
  funext i
  simp only [events,F,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]

theorem hull [Nonempty V] (h : TreewidthLE H t) (e : G ≤ H) (l : Local H J) :
    image G J = convexHull ℝ (events J '' {g | Small G t g}) := by
  obtain ⟨B,rk,par,r,p⟩ := plan h
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_image G J))
  · rintro _ ⟨f,hf,rfl⟩
    exact (p.mono e).hull J (l.bags p) f hf
  exact Set.image_mono fun _ hg => hg.1

theorem extreme [Nonempty V] (h : TreewidthLE H t) (e : G ≤ H) (l : Local H J)
    {u : I → ℝ} (hu : u ∈ (image G J).extremePoints ℝ) :
    ∃ f, Small G t f ∧ events J f = u := by
  rw [hull h e l] at hu
  exact extremePoints_convexHull_subset hu

theorem Small.clears {f : FracColoring G} (h : Small G t f) (J : I → Finset V → Prop) :
    ∃ q, 0 < q ∧ q^2 ≤ limit t (Fintype.card V) ∧ Clears q (events J f) := by
  classical
  obtain ⟨_,q,hq,hb,hc⟩ := h
  choose a ha using hc
  refine ⟨q,hq,hb,fun i => ⟨∑ S ∈ univ.filter (J i), a S,?_⟩⟩
  simp only [events,mul_sum,ha,Nat.cast_sum]

end FracDenom.Tree
