/-
A surviving exceptional triple has both members in the first block and its third letter fixed.
-/
import FracDenom.SwitchRowsCorner

open Finset
namespace FracDenom.SwitchRows

open TwoBlock
open scoped Classical
variable {V I : Type} {A B C D : I → V} {S T : Finset I}
variable {i j k l r s u v o : I} {x y z a b d : V} {σ τ : Equiv.Perm I}
variable {H K : (I → V) → (I → V) → Prop}
variable [Fintype I] (hc : 3 ≤ Fintype.card I) (g : Split A C)
variable (w : Laws (fun A C => Test A C a b d r) A C o)
include hc g w

theorem corner_lone (n : b ≠ d) (p : Has A b) (q : Has A d) (h : C r = a) : False := by
  obtain ⟨j,k,u,v,l⟩ := two_away hc r
  obtain ⟨σ,x,y⟩ := assign p q n u
  exact corner_left (g.permute σ (Equiv.refl _)) (w.first σ) h x y v l.symm u

theorem corner_pair (ad : a ≠ d) (bd : b ≠ d) (h : Test A C a b d r) : Both A a b := by
  rcases h with t|⟨⟨p,q⟩,v⟩|⟨⟨p,q⟩,v⟩
  · exact t
  · have y : Laws (fun A C => Test A C b a d r) A C o :=
      w.exchange fun _ _ => test_swap.symm
    exact (corner_lone hc g y ad p q v).elim
  exact (corner_lone hc g w bd p q v).elim

theorem corner_place (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (h : Both A a b)
    (τ : Equiv.Perm I) (k : τ o = o) : C (τ r) = d := by
  by_contra y
  rcases g.cover d with l|⟨i,hx⟩
  · obtain ⟨j,t,_⟩ := Witness.third hc r r
    obtain ⟨σ,f,z⟩ := assign h.1 h.2 ab t.symm
    obtain ⟨s,u⟩ := (has_comp A σ).mpr l
    exact corner_inside (g.permute σ τ) (w σ τ k) f z u t (indices f u ad) (indices z u bd)
  let s := τ.symm i
  have u : (C ∘ τ) s = d := by simp [s,hx]
  have n : r ≠ s := fun e => y (by rw [e]; exact u)
  obtain ⟨j,v,t⟩ := Witness.third hc r s
  obtain ⟨σ,f,z⟩ := assign h.1 h.2 ab v.symm
  exact corner_right (g.permute σ τ) (w σ τ k) f z u v n t

theorem corner_fixed (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (h : Test A C a b d r) :
    Both A a b ∧ C r = d ∧ r = o := by
  have q := corner_pair hc g w ad bd h
  have u := corner_place hc g w ab ad bd q
  have v : C r = d := u (Equiv.refl _) rfl
  refine ⟨q,v,?_⟩
  by_contra n
  obtain ⟨j,t,l⟩ := Witness.third hc r o
  have e := u (Equiv.swap r j) (Equiv.swap_apply_of_ne_of_ne (Ne.symm n) l.symm)
  rw [Equiv.swap_apply_left] at e
  exact t (g.right (e.trans v.symm))

end FracDenom.SwitchRows
