/-
Read a binary coefficient backwards. Keeping the residue
between zero and q-1 makes all preceding digit choices legal.
-/
import FracDenom.CeilInteger

namespace FracDenom.Rounded

variable {p q B c r h : ℕ}

def Aligned (p q B c r : ℕ) := ∃ l j : ℕ, B*r + l*q = c*p+j*q

theorem zero_residue (hr : r < q) (s : Aligned p q 1 0 r) : r = 0 := by
  obtain ⟨l,j,e⟩ := s
  rw [one_mul,zero_mul,zero_add] at e
  have g : q ∣ l*q := dvd_mul_left _ _
  have f : q ∣ r := (Nat.dvd_add_left g).mp (e.symm ▸ dvd_mul_left q j)
  by_contra h
  exact hr.not_ge (Nat.le_of_dvd (by omega) f)

theorem split_binary (hc : c < 2*B) :
    ∃ u h : ℕ, u < B ∧ h ≤ 1 ∧ c = u+h*B := by
  by_cases l : c < B
  · exact ⟨c,0,l,by decide,by simp⟩
  exact ⟨c-B,1,by omega,le_rfl,by omega⟩

theorem split_residue (hp : p ≤ q) (hr : r < q) (hh : h ≤ 1) :
    ∃ u i : ℕ, u < q ∧ Valid h i ∧ u+i*q+h*p = 2*r+q := by
  rcases show h = 0 ∨ h = 1 by omega with rfl|rfl
  · by_cases e : 2*r < q
    · exact ⟨2*r,1,e,by unfold Valid; omega,by omega⟩
    exact ⟨2*r-q,2,by omega,by unfold Valid; omega,by omega⟩
  by_cases e : 2*r < p
  · exact ⟨2*r+q-p,0,by omega,by unfold Valid; omega,by omega⟩
  by_cases f : 2*r < p+q
  · exact ⟨2*r-p,1,by omega,by unfold Valid; omega,by omega⟩
  exact ⟨2*r-p-q,2,by omega,by unfold Valid; omega,by omega⟩

theorem previous {r' i : ℕ} (s : Aligned p q (2*B) (c+h*B) r')
    (e : r+i*q+h*p = 2*r'+q) : Aligned p q B c r := by
  obtain ⟨l,j,d⟩ := s
  refine ⟨i*B+l,B+j,?_⟩
  linarith only [d,congrArg (B * ·) e]

theorem last_residue (hp : p ≤ q) (hb : B ≤ q) : Aligned p q B (q-B) (q-p) := by
  refine ⟨p,B,?_⟩
  linarith only [congrArg (B * ·) (Nat.sub_add_cancel hp),
    congrArg (· * p) (Nat.sub_add_cancel hb)]

end FracDenom.Rounded
