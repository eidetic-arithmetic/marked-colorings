/-
Permuting one block puts its two chosen letters off any prescribed row.
-/
import FracDenom.SwitchRowsLaw

open Finset
namespace FracDenom.SwitchRows

open TwoBlock
open scoped Classical
variable {V I : Type} {A B C D : I → V} {S T : Finset I}
variable {i j k l r s u v o : I} {x y z a b d : V} {σ τ : Equiv.Perm I}
variable {H K : (I → V) → (I → V) → Prop}

theorem arrange (n : i ≠ j) (d : k ≠ l) :
    ∃ σ : Equiv.Perm I, σ i = k ∧ σ j = l := by
  let τ := Equiv.swap i k
  have u : τ i = k := Equiv.swap_apply_left ..
  have v : k ≠ τ j := u ▸ τ.injective.ne n
  refine ⟨τ.trans (Equiv.swap (τ j) l),?_,?_⟩
  · rw [Equiv.trans_apply,u,Equiv.swap_apply_of_ne_of_ne v d]
  exact Equiv.swap_apply_left ..

theorem assign (p : Has A a) (q : Has A b) (d : a ≠ b) (n : i ≠ j) :
    ∃ σ : Equiv.Perm I, (A ∘ σ) i = a ∧ (A ∘ σ) j = b := by
  obtain ⟨k,rfl⟩ := p
  obtain ⟨l,rfl⟩ := q
  obtain ⟨σ,x,y⟩ := arrange n (show k ≠ l from fun w => d (congrArg A w))
  exact ⟨σ,by simp [x],by simp [y]⟩

theorem indices (p : A i = a) (q : A j = b) (n : a ≠ b) : i ≠ j :=
  fun h => n (p.symm.trans ((congrArg A h).trans q))

variable [Fintype I]

theorem two_away (hc : 3 ≤ Fintype.card I) (r : I) :
    ∃ i j, i ≠ j ∧ i ≠ r ∧ j ≠ r := by
  obtain ⟨j,w,_⟩ := Witness.third hc r r
  obtain ⟨i,u,v⟩ := Witness.third hc j r
  exact ⟨i,j,u,v,w⟩

theorem majority_first (hc : 3 ≤ Fintype.card I) (g : Split A C)
    (w : Laws (fun A _ => Two A a b d) A C o)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (l : Both A a b) : False := by
  rcases g.cover d with ⟨k,h⟩|⟨k,h⟩
  · obtain ⟨⟨i,f⟩,⟨j,z⟩⟩ := l
    exact majority_inside g (w.first (Equiv.refl _)) f z h
      (indices f z ab) (indices f h ad) (indices z h bd)
  obtain ⟨i,j,t,x,y⟩ := two_away hc k
  obtain ⟨σ,f,z⟩ := assign l.1 l.2 ab t
  exact majority_out (g.permute σ (Equiv.refl _)) (w.first σ) f z h t x y

theorem majority (hc : 3 ≤ Fintype.card I) (g : Split A C)
    (w : Laws (fun A _ => Two A a b d) A C o)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (l : Two A a b d) : False := by
  rcases l with l|l|l
  · exact majority_first hc g w ab ad bd l
  · exact majority_first hc g (w.exchange (K:=fun A _ => Two A a d b) (fun _ _ => by unfold Two Both; tauto)) ad ab bd.symm l
  exact majority_first hc g (w.exchange (K:=fun A _ => Two A b d a) (fun _ _ => two_cycle.symm)) bd ab.symm ad.symm l

end FracDenom.SwitchRows
