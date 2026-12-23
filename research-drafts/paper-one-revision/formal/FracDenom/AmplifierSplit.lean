/-
Using the two outer tips changes the constant in the doubling recurrence from three to seven.
-/
import FracDenom.AmplifierFork

open Finset
namespace FracDenom.Amplifier

open Excess
variable {Ω : Type} [DecidableEq Ω] {s d x y q t : ℕ}
    {A B C D H P R S T U V W X Y Z : State Ω s}
    {F K L M : Finset Ω}

def SplitStep (A B Z : State Ω s) : Prop :=
  ∃ C₀ C₁ C₂ C₃ C₄ J K U R S H P T V,
    Fork C₀ C₁ C₂ C₃ C₄ J B K ∧ Step A J K Z U R S H P T V

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem charged (h : SplitStep A B Z) : dist A Z ≤ 2*dist A B + 7*d := by
  obtain ⟨C₀,C₁,C₂,C₃,C₄,J,N,U,R,S,H,P,T,V,r,t⟩ := h
  obtain ⟨i,j⟩ := spread l r
  have e := charge l t
  have := triangle A B J
  have := triangle A B N
  omega

theorem split_double (A Z : State Ω s) (q : ℕ) :
    dist A Z ≤ (2*q+7)*d ↔ ∃ B, dist A B ≤ q*d ∧ SplitStep A B Z := by
  constructor
  · intro w
    rw [add_mul,mul_assoc] at w
    obtain ⟨Y,y,U,R,S,H,P,T,V,v⟩ := (twice l A Z (q*d+2*d)).mp (by omega)
    obtain ⟨B,b,i⟩ := intermediate y
    obtain ⟨C₁,C₂,C₃,C₄,a⟩ := split l i
    exact ⟨B,b,Y,C₁,C₂,C₃,C₄,Y,Y,U,R,S,H,P,T,V,a,v⟩
  rintro ⟨B,b,r⟩
  rw [add_mul,mul_assoc]
  exact (charged l r).trans (by omega)

end FracDenom.Amplifier
