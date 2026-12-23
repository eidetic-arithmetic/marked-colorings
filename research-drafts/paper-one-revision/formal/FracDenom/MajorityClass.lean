/-
All marked triples at the descent budget have either full star weight or the unique two-fold remainder.
-/
import FracDenom.MajoritySubtract

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}

theorem Trim.remainder (p : Cube t W) (s : Trim t m b d e) (he : b+d+e+h=t) :
    Cover h (rem m.pa b) (rem m.rot.pa d) (rem m.rot.rot.pa e) m.M (trace W) := by
  refine ⟨p.size,p.free m,s.first.zero,s.second.zero,s.third.zero,?_,?_⟩
  · have ht : mass m.pa + mass m.rot.pa + mass m.rot.rot.pa + m.M.card = Fintype.card Ω :=
      m.total
    rw [s.first.sum,s.second.sum,s.third.sum] at ht
    have hs := p.names
    rw [← he] at hs
    simp only [mul_add] at hs
    omega
  intro i j k
  have := p.supplied m i j k
  unfold rem
  omega

def Exceptional (m : Marking W) (b d e : ℕ) :=
  ∃ y z, Pattern (rem m.pa b) (rem m.rot.pa d) (rem m.rot.rot.pa e) m.M (trace W) y z

theorem Trim.classify (p : Cube t W) (s : Trim t m b d e) :
    b+d+e=t ∨ (b+d+e+2=t ∧
      (Exceptional m b d e ∨ Exceptional m.rot d e b ∨ Exceptional m.rot.rot e b d)) := by
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le s.bound
  have hs := s.remainder p hh.symm
  rcases hs.layers with rfl|rfl
  · exact .inl (by omega)
  exact .inr ⟨hh.symm,hs.patterns⟩

theorem Cube.classify (p : Cube t W) (m : Marking W) :
    ∃ b d e, Trim t m b d e ∧ (b+d+e=t ∨ (b+d+e+2=t ∧
      (Exceptional m b d e ∨ Exceptional m.rot d e b ∨ Exceptional m.rot.rot e b d))) := by
  obtain ⟨b,d,e,h⟩ := p.trim m
  exact ⟨_,_,_,h,h.classify p⟩

end FracDenom.Majority
