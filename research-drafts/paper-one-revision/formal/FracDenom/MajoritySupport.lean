/-
On three axes, a support with no fixed coordinate lies in a ball or has size at most four.
-/
import FracDenom.BlocksCross
import FracDenom.BlocksClasses

open Finset SimpleGraph
namespace FracDenom.Majority

variable {I : Type} {A : I → I → I → Prop} {x y z u v w : I}

def Near (a b c i j k : I) : Prop :=
  (a = i ∧ b = j) ∨ (b = j ∧ c = k) ∨ (c = k ∧ a = i)

def Around (A : I → I → I → Prop) (a b c : I) :=
  ∀ ⦃i j k⦄, A i j k → Near a b c i j k

def Small (A : I → I → I → Prop) :=
  ∃ p q r s : I × I × I, ∀ i j k, A i j k →
    (i,j,k) = p ∨ (i,j,k) = q ∨ (i,j,k) = r ∨ (i,j,k) = s

structure Free (A : I → I → I → Prop) : Prop where
  meet : ∀ ⦃x y z i j k⦄, A x y z → A i j k → x = i ∨ y = j ∨ z = k
  first : ∀ i, ∃ x y z, A x y z ∧ i ≠ x
  second : ∀ j, ∃ x y z, A x y z ∧ j ≠ y
  third : ∀ k, ∃ x y z, A x y z ∧ k ≠ z

def turn (A : I → I → I → Prop) (x y z : I) := A z x y

theorem Free.rot (p : Free A) : Free (turn A) where
  meet _ _ _ _ _ _ h g := by have := p.meet h g; tauto
  first i := by obtain ⟨x,y,z,h,k⟩ := p.second i; exact ⟨y,z,x,h,k⟩
  second j := by obtain ⟨x,y,z,h,k⟩ := p.third j; exact ⟨y,z,x,h,k⟩
  third k := by obtain ⟨x,y,z,h,k⟩ := p.first k; exact ⟨y,z,x,h,k⟩

theorem Free.pair (p : Free A) (a : I) :
    ∃ x y z u v, A x y z ∧ A u v z ∧ x ≠ u ∧ y ≠ v := by
  obtain ⟨x,y,z,h,-⟩ := p.first a
  obtain ⟨u,v,w,g,hu⟩ := p.first x
  by_cases hv : y = v
  · subst v
    obtain ⟨i,j,k,b,hj⟩ := p.second y
    by_cases hi : x = i
    · subst i
      obtain rfl := ((p.meet g b).resolve_left (Ne.symm hu)).resolve_left hj
      exact ⟨_,_,_,_,_,g,b,Ne.symm hu,hj⟩
    obtain rfl := ((p.meet h b).resolve_left hi).resolve_left hj
    exact ⟨_,_,_,_,_,h,b,hi,hj⟩
  obtain rfl := ((p.meet h g).resolve_left hu).resolve_left hv
  exact ⟨_,_,_,_,_,h,g,hu,hv⟩

end FracDenom.Majority
