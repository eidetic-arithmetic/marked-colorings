/-
Iteration on actual graphs, with the values of both terminals
specified. No quotient or palette blow-up is used.
-/
import FracDenom.HalfCell
import FracDenom.HalfPrice

open SimpleGraph
namespace FracDenom.Halves
open Excess Seam

variable {V : Type} {G : SimpleGraph V} {t : ℕ} {a b : V} {e : a ≠ b}

def Rows (G : SimpleGraph V) (a b : V) (t : ℕ) :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (k d : ℕ), Fintype.card Ω = 2*k+d →
    ∀ A B : State Ω k, chain d t A B ↔
      ∃ T : V → State Ω k, Valid G apart T ∧ T a = A ∧ T b = B

theorem initial : Rows opener 0 1 0 := by
  intro Ω _ _ k d hn A B
  rw [chain]
  exact opener_iff hn A B

def attach (G : SimpleGraph V) (e : a ≠ b) := graph G e (n := 20) cell

theorem Rows.next (h : Rows G a b t) (e : a ≠ b) :
    Rows (attach G e) (link e 20 2) (link e 20 3) (t+1) := by
  intro Ω _ _ k d hn C D
  rw [chain]
  constructor
  · rintro ⟨A,B,hr,hs⟩
    obtain ⟨F,hF,ha,hb⟩ := (h Ω k d hn A B).mp hr
    obtain ⟨T,hT,h₁,h₂,h₃,h₄⟩ := (cell_iff hn A B C D).mp hs
    have he := paste_right (n := 20) e (ha.trans h₁.symm) (hb.trans h₂.symm)
    exact ⟨paste F (n := 20) T,Seam.join e (ha.trans h₁.symm) (hb.trans h₂.symm) hF hT,
      (he 2).trans h₃,(he 3).trans h₄⟩
  · rintro ⟨F,hF,rfl,rfl⟩
    exact ⟨F (.inl a),F (.inl b),(h Ω k d hn _ _).mpr ⟨_,Seam.left hF,rfl,rfl⟩,
      (cell_iff hn _ _ _ _).mpr ⟨_,Seam.right hF,rfl,rfl,rfl,rfl⟩⟩

def finish (G : SimpleGraph V) (e : a ≠ b) := graph G e (n := 5) endcap

def Matches (G : SimpleGraph V) (x y : V) (t : ℕ) :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (k d : ℕ), Fintype.card Ω = 2*k+d →
    ∀ w, solution Ω k d t w ↔
      ∃ T : V → State Ω k, Valid G apart T ∧ (w = true → apart (T x) (T y))

theorem Rows.cap (h : Rows G a b t) (e : a ≠ b) :
    Matches (finish G e) (link e 5 2) (link e 5 1) t := by
  intro Ω _ _ k d hn w
  constructor
  · rintro ⟨A,B,Z,hr,hs,hb⟩
    obtain ⟨F,hF,ha,hb'⟩ := (h Ω k d hn A B).mp hr
    obtain ⟨T,hT,h₁,h₂,h₃⟩ := (endcap_iff hn A B Z).mp hs
    have he := paste_right (n := 5) e (ha.trans h₁.symm) (hb'.trans h₂.symm)
    refine ⟨paste F (n := 5) T,Seam.join e (ha.trans h₁.symm) (hb'.trans h₂.symm) hF hT,?_⟩
    rw [he,he,h₂,h₃]
    exact hb
  · rintro ⟨F,hF,hb⟩
    exact ⟨F (.inl a),F (.inl b),F (link e 5 2),
      (h Ω k d hn _ _).mpr ⟨_,Seam.left hF,rfl,rfl⟩,
      (endcap_iff hn _ _ _).mpr ⟨_,Seam.right hF,rfl,rfl,rfl⟩,hb⟩

end FracDenom.Halves
