/-
The intervals left by the last reset fit together with the interval from doubling.
-/
import FracDenom.KeyboardTest

open Finset SimpleGraph
namespace FracDenom.Keyboard

variable {M q t h : ℕ} {S : ℕ → Prop}

def Next (S : ℕ → Prop) (f : Bool → ℕ → ℕ) : ℕ → Prop := fun t =>
  ∃ q, S q ∧ ∃ i, f i q = t

def zone (M t : ℕ) := 2 ≤ t ∧ t ≤ M
def headSet (M : ℕ) := Next (Next (Next (zone M) twice) shift) shift
def middleSet (M : ℕ) := Next (Next (Next (headSet M) unit) shift) shift
def nearSet (M : ℕ) := Next (Next (middleSet M) unit) shift
def finalSet (M : ℕ) := Next (Next (nearSet M) unit) shift

lemma shifted (S : ℕ → Prop) (t : ℕ) :
    Next S shift t ↔ 1 ≤ t ∧ S (t-1) ∨ 2 ≤ t ∧ S (t-2) := by
  constructor
  · rintro ⟨q,h,(_|_),rfl⟩ <;> simp [shift,h]
  · rintro (⟨l,h⟩|⟨l,h⟩)
    · exact ⟨_,h,true,by simp [shift]; omega⟩
    · exact ⟨_,h,false,by simp [shift]; omega⟩

lemma reset_at (h : ∃ q, S q) (t : ℕ) :
    Next S unit t ↔ t = 1 ∨ 1 ≤ t ∧ S (t-1) := by
  constructor
  · rintro ⟨q,v,(_|_),rfl⟩ <;> simp [unit,step,v]
  rintro (rfl|⟨l,g⟩)
  · obtain ⟨q,v⟩ := h
    exact ⟨q,v,true,rfl⟩
  · exact ⟨_,g,false,by simp [unit,step]; omega⟩

theorem from_double (m : 2 ≤ M) (t : ℕ) :
    Next (Next (zone M) twice) shift t ↔
      (2 ≤ t ∧ t ≤ 3) ∨ (9 ≤ t ∧ t ≤ 2*M+6) := by
  constructor
  · rintro ⟨_,⟨q,⟨a,b⟩,i,rfl⟩,j,rfl⟩
    cases i <;> cases j <;> simp only [shift,twice,step,Bool.false_eq_true,↓reduceIte] <;> omega
  rintro (⟨l,u⟩|⟨l,u⟩)
  · refine ⟨1,⟨2,⟨le_rfl,m⟩,true,rfl⟩,decide (t=2),?_⟩
    simp only [shift,decide_eq_true_eq]
    split <;> omega
  let q := (t-5)/2
  have e : zone M q := by unfold zone q; omega
  refine ⟨2*q+4,⟨q,e,false,rfl⟩,decide (t=2*q+5),?_⟩
  simp only [shift,decide_eq_true_eq]
  unfold q
  split <;> omega

theorem from_head (m : 2 ≤ M) (t : ℕ) :
    headSet M t ↔ (3 ≤ t ∧ t ≤ 5) ∨ (10 ≤ t ∧ t ≤ 2*M+8) := by
  simp only [headSet,shifted,from_double m]
  omega

theorem from_middle (m : 2 ≤ M) (t : ℕ) :
    middleSet M t ↔ (3 ≤ t ∧ t ≤ 10) ∨ (13 ≤ t ∧ t ≤ 2*M+13) := by
  have e : ∃ z, headSet M z := ⟨3,(from_head m _).mpr (by omega)⟩
  simp only [middleSet,shifted,reset_at e,from_head m]
  omega

theorem from_near (m : 2 ≤ M) (t : ℕ) :
    nearSet M t ↔ (2 ≤ t ∧ t ≤ 3) ∨ (5 ≤ t ∧ t ≤ 13) ∨ (15 ≤ t ∧ t ≤ 2*M+16) := by
  have e : ∃ z, middleSet M z := ⟨3,(from_middle m _).mpr (by omega)⟩
  simp only [nearSet,shifted,reset_at e,from_middle m]
  omega

theorem interval (m : 2 ≤ M) : finalSet M = zone (2*M+19) := by
  have e : ∃ z, nearSet M z := ⟨2,(from_near m _).mpr (by omega)⟩
  funext t
  apply propext
  simp only [finalSet,zone,shifted,reset_at e,from_near m]
  omega

theorem complete (m : 2 ≤ M) : Next (zone M) stop = fun t => 1 ≤ t ∧ t ≤ M := by
  funext t
  apply propext
  constructor
  · rintro ⟨q,⟨a,b⟩,(_|_),rfl⟩ <;> simp only [stop,step,id,Bool.false_eq_true,↓reduceIte] <;> omega
  · rintro ⟨a,b⟩
    by_cases h : t = 1
    · exact ⟨2,⟨le_rfl,m⟩,true,h.symm⟩
    exact ⟨t,⟨by omega,b⟩,false,rfl⟩

end FracDenom.Keyboard
