/-
Evaluation at arbitrary named boundary lists, including the two copies in the branched piece.
-/
import FracDenom.AmplifierValid

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}

def Rows (G : SimpleGraph V) (a b : V) (q : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (s d : ℕ), Fintype.card Ω = 3*s+d →
    ∀ A B : State Ω s, dist A B ≤ q*d ↔
      ∃ T : V → State Ω s, Valid G apart T ∧ T a = A ∧ T b = B

def Carries (H : SimpleGraph (Face n)) (x y : Face n) (q r : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (s d : ℕ), Fintype.card Ω = 3*s+d →
    ∀ A B : State Ω s, dist A B ≤ r*d ↔
      ∃ T : Face n → State Ω s, Valid H apart T ∧ dist (T 0) (T 1) ≤ q*d ∧ T x = A ∧ T y = B

theorem Rows.insert (w : Rows G a b q) (e : a ≠ b) (h : Carries H x y q r) :
    Rows (Seam.graph G e H) (link e n x) (link e n y) r := by
  intro Ω _ _ s d l A B
  rw [h Ω s d l]
  constructor
  · rintro ⟨T,t,i,u,v⟩
    obtain ⟨F,f,ha,hb⟩ := (w Ω s d l _ _).mp i
    exact ⟨paste F T,Seam.join e ha hb f t,(paste_right e ha hb _).trans u,
      (paste_right e ha hb _).trans v⟩
  rintro ⟨F,f,rfl,rfl⟩
  exact ⟨_,Seam.right f,(w Ω s d l _ _).mpr ⟨_,Seam.left f,rfl,rfl⟩,rfl,rfl⟩

theorem start_rows : Rows start 0 1 1 := by
  intro Ω _ _ s d l A B
  rw [one_mul,diamond l]
  constructor
  · rintro ⟨P,Q,z⟩
    exact ⟨![A,B,P,Q],(start_valid _).mpr z,rfl,rfl⟩
  rintro ⟨T,h,rfl,rfl⟩
  exact ⟨T 2,T 3,(start_valid _).mp h⟩

theorem single_rows (q : ℕ) : Carries (n := 3) single 2 3 q (q+1) := by
  intro Ω _ _ s d l C W
  rw [plus l]
  constructor
  · rintro ⟨X,Y,D,i,z⟩
    exact ⟨![X,Y,C,W,D],(single_valid _).mpr z,i,rfl,rfl⟩
  rintro ⟨T,h,i,rfl,rfl⟩
  exact ⟨T 0,T 1,T 4,i,(single_valid _).mp h⟩

theorem short_rows (q : ℕ) : Carries (n := 11) short 10 11 q (2*q+4) := by
  intro Ω _ _ s d l C W
  rw [show 2*q+4=2*q+3+1 by omega,plus l]
  constructor
  · rintro ⟨A,Z,D,i,z⟩
    obtain ⟨B,j,U,R,S,H,P,T,V,w⟩ := (double l A Z q).mp i
    exact ⟨![A,B,Z,U,R,S,H,P,T,V,C,W,D],(short_valid _).mpr ⟨w,z⟩,j,rfl,rfl⟩
  rintro ⟨F,h,i,rfl,rfl⟩
  obtain ⟨w,z⟩ := (short_valid _).mp h
  exact ⟨F 0,F 2,F 12,(double l ..).mpr
    ⟨F 1,i,F 3,F 4,F 5,F 6,F 7,F 8,F 9,w⟩,z⟩

set_option maxHeartbeats 500000 in
theorem branch_rows (q : ℕ) : Carries (n := 18) branched 17 18 q (2*q+8) := by
  intro Ω _ _ s d l C W
  rw [show 2*q+8=2*q+7+1 by omega,plus l]
  constructor
  · rintro ⟨A,Z,D,i,z⟩
    obtain ⟨B,j,C₀,C₁,C₂,C₃,C₄,J,K,U,R,S,H,P,T,V,f,w⟩ := (split_double l A Z q).mp i
    exact ⟨![A,B,Z,U,R,S,H,P,T,V,C₀,C₁,C₂,C₃,C₄,J,K,C,W,D],
      (branched_valid _).mpr ⟨f,w,z⟩,j,rfl,rfl⟩
  rintro ⟨F,h,i,rfl,rfl⟩
  obtain ⟨f,w,z⟩ := (branched_valid _).mp h
  exact ⟨F 0,F 2,F 19,(split_double l ..).mpr ⟨F 1,i,
    F 10,F 11,F 12,F 13,F 14,F 15,F 16,F 3,F 4,F 5,F 6,F 7,F 8,F 9,f,w⟩,z⟩

end FracDenom.Amplifier
