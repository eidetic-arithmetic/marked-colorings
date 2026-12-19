/-
On arbitrary (possibly nonoptimal) palettes one still has a
projection after multiplying both palette and fold by the fiber size.
-/
import FracDenom.GirthFace

open SimpleGraph Finset
namespace FracDenom.Girth
variable {P Ω : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω]
    {n p s m : ℕ} {R : SimpleGraph P} {G : SimpleGraph (Point P n)}

theorem count_total (f : Fold G Ω s) (v : P) :
    ∑ o, count (f.cls o) v = n*s := by
  have he (o) : count (f.cls o) v = ∑ i : Fin n,
      if o ∈ f.colors (v,i) then 1 else (0:ℕ) := by
    simp [count,slice,sum_boole]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_boole]
  simp [f.size]

variable (h : Links R p G) (hp : 0 < p) (hn : 0 < n) (C : R.Coloring (Fin p))
include h hp hn C

theorem Links.dilate (f : Fold G Ω s) :
    ∃ u : Fold R (Ω × Fin n) (n*s), ∀ o v,
      (univ.filter fun i => (o,i) ∈ u.colors v).card = count (f.cls o) v := by
  let S (o : Ω) := (h.exact hp hn C (f.indep o)).some
  let F (v : P) := univ.filter fun x : Ω × Fin n => x.2 ∈ (S x.1).colors v
  refine ⟨⟨F,?_,?_⟩,?_⟩
  · intro v
    have he : (F v).card = ∑ x : Ω × Fin n,
        if x.2 ∈ (S x.1).colors v then 1 else (0:ℕ) := by simp [F,sum_boole]
    rw [he,Fintype.sum_prod_type]
    simp_rw [sum_boole]
    simp [Schedule.size,count_total]
  · intro v w e
    rw [Finset.disjoint_left]
    rintro ⟨o,i⟩ h₁ h₂
    exact Finset.disjoint_left.mp ((S o).separate e) (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  · intro o v
    simp [F,Schedule.size]

theorem Links.hasFold (e : HasFold G s m) : HasFold R (n*s) (n*m) := by
  classical
  obtain ⟨U,i,rfl,⟨f⟩⟩ := e
  obtain ⟨u,_⟩ := h.dilate hp hn C f
  exact ⟨_,inferInstance,by rw [Fintype.card_prod,Fintype.card_fin,mul_comm],⟨u⟩⟩

end FracDenom.Girth
