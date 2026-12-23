/-
The two possible off-plane pairs and the classification of the supports.
-/
import FracDenom.MajoritySupport

open Finset SimpleGraph
namespace FracDenom.Majority

variable {I : Type} {A : I → I → I → Prop} {x y z u v w : I}

variable (p : Free A)
include p

theorem Free.outside (h : A x y z) (g : A u v z) (hu : x ≠ u) (hv : y ≠ v)
    {i j k} (b : A i j k) (hk : z ≠ k) :
    i = x ∧ j = v ∨ i = u ∧ j = y := by
  have h₁ : x = i ∨ y = j := by have := p.meet h b; tauto
  have h₂ : u = i ∨ v = j := by have := p.meet g b; tauto
  rcases h₁ with rfl|rfl <;> rcases h₂ with e|e
  · exact (hu e.symm).elim
  · exact .inl ⟨rfl,e.symm⟩
  · exact .inr ⟨e.symm,rfl⟩
  · exact (hv e.symm).elim

theorem Free.shape (a : I) : (∃ x y z, Around A x y z) ∨ Small A := by
  obtain ⟨x,y,z,u,v,h,g,hu,hv⟩ := p.pair a
  have H := @Free.outside _ _ _ _ _ _ _ p h g hu hv
  by_cases hx : ∃ k, A x v k ∧ z ≠ k
  · obtain ⟨w,hw,hn⟩ := hx
    by_cases hy : ∃ k, A u y k ∧ z ≠ k
    · obtain ⟨d,hd,hz⟩ := hy
      obtain rfl := ((p.meet hw hd).resolve_left hu).resolve_left (Ne.symm hv)
      refine Or.inr ⟨(x,y,z),(u,v,z),(x,v,w),(u,y,w),?_⟩
      intro i j k b
      by_cases hk : z = k
      · subst k
        have h₁ : x = i ∨ v = j := by have := p.meet hw b; have := Ne.symm hn; tauto
        have h₂ : u = i ∨ y = j := by have := p.meet hd b; have := Ne.symm hn; tauto
        rcases h₁ with rfl|rfl <;> rcases h₂ with e|e
        · exact (hu e.symm).elim
        · exact Or.inl (by rw [e])
        · exact Or.inr (Or.inl (by rw [e]))
        · exact (hv e).elim
      rcases H b hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have he := ((p.meet b hd).resolve_left hu).resolve_left (Ne.symm hv)
        exact Or.inr (Or.inr (Or.inl (by rw [he])))
      have he := ((p.meet hw b).resolve_left hu).resolve_left (Ne.symm hv)
      exact Or.inr (Or.inr (Or.inr (by rw [he])))
    refine Or.inl ⟨x,v,z,?_⟩
    intro i j k b
    by_cases hk : z = k
    · have := p.meet hw b
      have : w ≠ k := (hk ▸ hn.symm)
      unfold Near
      tauto
    rcases H b hk with h|⟨rfl,rfl⟩
    · exact .inl ⟨h.1.symm,h.2.symm⟩
    exact (hy ⟨_,b,hk⟩).elim
  obtain ⟨i,j,k,b,hk⟩ := p.third z
  rcases H b hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hx ⟨_,b,hk⟩).elim
  refine Or.inl ⟨i,j,z,?_⟩
  intro l m n e
  by_cases he : z = n
  · have := p.meet b e
    have : k ≠ n := he ▸ hk.symm
    unfold Near
    tauto
  rcases H e he with ⟨rfl,rfl⟩|h'
  · exact (hx ⟨_,e,he⟩).elim
  exact .inl ⟨h'.1.symm,h'.2.symm⟩

end FracDenom.Majority
