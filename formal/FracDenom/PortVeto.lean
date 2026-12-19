/- A single endpoint edge vetoes the whole synchronized event, not just part of it. -/
import FracDenom.PortChain
open Finset SimpleGraph
namespace FracDenom.PortChain

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
noncomputable section

theorem singleton_event (f : FracColoring (graph G)) (hf : f.weight = 3) (v w : V) :
    eventMass f.w {root G v 0} {root G w 0} = eventMass f.w (mark G v) (mark G w) := by
  unfold eventMass
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hI : f.w I = 0
  · simp [hI]
  · have h : MeetsBoth {root G v 0} {root G w 0} I ↔ MeetsBoth (mark G v) (mark G w) I := by
      unfold MeetsBoth
      rw [meets_mark G f hf hI v, meets_mark G f hf hI w]
      simp [Finset.Nonempty,project]
    simp only [h]

theorem singleton_join_eq {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) (x y : U) :
    joinAB H {x} {y} = H ⊔ edge x y := by
  ext a b
  simp only [joinAB_adj, Finset.mem_singleton, sup_adj, edge_adj]
  tauto

/-- The degree bound survives adding just the edge between the two first roots. -/
theorem single_edge_degree {v w : V} (h : v ≠ w) :
    DegLE (graph G ⊔ edge (root G v 0) (root G w 0)) 4 := by
  rw [← singleton_join_eq]
  apply DegLE.mono _ (degree_join G h)
  intro a b hab
  simp only [joinAB_adj, Finset.mem_singleton] at hab
  rw [joinAB_adj]
  rcases hab with hab | ⟨hne,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact Or.inl hab
  · exact Or.inr ⟨hne,Or.inl ⟨by simp [mark],by simp [mark]⟩⟩
  · exact Or.inr ⟨hne,Or.inr ⟨by simp [mark],by simp [mark]⟩⟩

theorem single_edge_veto {v w : V} (h : v ≠ w)
    (hchi : fracChromaticNumber (graph G) = 3) {ε : ℝ} (hε : 0 < ε)
    (hforced : ∀ f : FracColoring (graph G), f.weight = 3 →
      eventMass f.w (mark G v) (mark G w) = ε) :
    ¬ (graph G).Adj (root G v 0) (root G w 0) ∧
    DegLE (graph G ⊔ edge (root G v 0) (root G w 0)) 4 ∧
      3 < fracChromaticNumber (graph G ⊔ edge (root G v 0) (root G w 0)) ∧
      fracChromaticNumber (graph G ⊔ edge (root G v 0) (root G w 0)) ≤ 3 + ε := by
  have hne : root G v 0 ≠ root G w 0 := fun he => h (congrArg Sigma.fst he)
  have hd : Disjoint ({root G v 0} : Finset (Vertex G)) {root G w 0} := by simpa using hne
  have hlt := lt_fracChromaticNumber_joinAB hd (fun f hf => by
    rw [singleton_event G f (hf.trans hchi), hforced f (hf.trans hchi)]
    exact hε)
  rw [singleton_join_eq, hchi] at hlt
  have hna : ¬ (graph G).Adj (root G v 0) (root G w 0) := by
    intro ha
    have he : edge (root G v 0) (root G w 0) ≤ graph G :=
      (edge_le_iff _).2 (Or.inr ha)
    rw [sup_eq_left.2 he,hchi] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨f,hf⟩ := exists_optimal (graph G)
  have hu := fracChromaticNumber_joinAB_le f hd
  rw [singleton_join_eq, singleton_event G f (hf.trans hchi), hforced f (hf.trans hchi),hf,hchi] at hu
  exact ⟨hna,single_edge_degree G h,hlt,hu⟩
end
end FracDenom.PortChain
