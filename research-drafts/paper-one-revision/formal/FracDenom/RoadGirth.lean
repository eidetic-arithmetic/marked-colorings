/-
A girth certificate with one integer height per old vertex
for each route. Interpolate the heights on the other routes.
-/
import FracDenom.RoadGraph

open SimpleGraph
namespace FracDenom.Roads
open Classical
noncomputable section

variable {V E : Type} {R : Roads V E} {g i j : ℕ} {e f : E} {D : V → ℕ}

structure Certificate (R : Roads V E) (g : ℕ) (e : E) (D : V → ℕ) : Prop where
  gap : D (R.src e)+g ≤ D (R.dst e)+R.len e
  near : ∀ l, l ≠ e → D (R.src l) ≤ D (R.dst l)+R.len l ∧ D (R.dst l) ≤ D (R.src l)+R.len l

def value (R : Roads V E) (D : V → ℕ) (e : E) (i : ℕ) (f : E) (j : ℕ) :=
  if f = e then if j ≤ i then D (R.src f)+i-j else D (R.dst f)+i+(R.len f-j)
  else min (D (R.src f)+i+j) (D (R.dst f)+i+(R.len f-j))

def level (R : Roads V E) (D : V → ℕ) (e : E) (i : ℕ) : R.Site → ℕ :=
  Sum.elim (fun v => D v+i) (fun a => R.value D e i a.1 (a.2.val+1))

variable (c : R.Certificate g e D) (hi : i < R.len e)
include c hi

theorem Certificate.eval (hj : j ≤ R.len f) :
    R.level D e i (R.pt f j) = R.value D e i f j := by
  by_cases hz : j = 0
  · subst j
    rw [start]
    change D (R.src f)+i = _
    by_cases he : f = e
    · simp [value,he]
    have := c.near f he
    simp only [value,ite_eq_right he]
    omega
  by_cases ht : j = R.len f
  · subst j
    rw [finish]
    change D (R.dst f)+i = _
    by_cases he : f = e
    · subst f; simp [value,hi.not_ge]
    have := c.near f he
    simp only [value,ite_eq_right he]
    omega
  unfold len at *
  rw [pt,Ear.at_interior (by omega) (by omega)]
  change R.value D e i f (j-1+1) = _
  rw [Nat.sub_add_cancel (by omega)]

omit c hi in
theorem unit (hj : j < R.len f)
    (hn : f ≠ e ∨ j ≠ i) :
    R.value D e i f (j+1) ≤ R.value D e i f j + 1 ∧
    R.value D e i f j ≤ R.value D e i f (j+1) + 1 := by
  by_cases he : f = e
  · have := hn.resolve_left (not_not.mpr he)
    simp only [value,ite_eq_left he]
    split_ifs <;> omega
  simp only [value,ite_eq_right he]
  omega

theorem Certificate.step (x y : R.Site) (h : R.graph.Adj x y)
    (hn : s(R.pt e i,R.pt e (i+1)) ≠ s(x,y)) :
    R.level D e i y ≤ R.level D e i x + 1 := by
  obtain ⟨l,k,hk,h⟩ := h
  have hu : l ≠ e ∨ k ≠ i := by
    by_contra! he
    obtain ⟨rfl,rfl⟩ := he
    exact hn (Sym2.eq_iff.mpr h).symm
  have hs := unit (D := D) hk hu
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [c.eval hi hk.le,c.eval hi hk]
  · exact hs.1
  exact hs.2

theorem Certificate.detour (w : R.graph.Walk (R.pt e i) (R.pt e (i+1)))
    (hw : s(R.pt e i,R.pt e (i+1)) ∉ w.edges) : g ≤ w.length+1 := by
  have h := Theta.distance_bound (c.step hi) w hw
  rw [c.eval hi hi.le,c.eval hi hi] at h
  simp only [value,ite_true,le_refl,ite_eq_right (show ¬i+1 ≤ i by omega)] at h
  have := c.gap
  omega

omit c hi in
theorem girth (h : ∀ e, ∃ D, R.Certificate g e D) : g ≤ R.graph.egirth := by
  apply le_egirth.mpr
  intro x w hw
  cases w with
  | nil => exact (hw.ne_nil rfl).elim
  | @cons _ y _ he w =>
    have hn := ((Walk.isTrail_cons ..).mp hw.isTrail).2
    rw [Walk.length_cons]
    obtain ⟨e,i,hi,hxy⟩ := he
    obtain ⟨D,hD⟩ := h e
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hh := hD.detour hi w.reverse (by simpa using hn)
      rw [Walk.length_reverse] at hh
      exact_mod_cast hh
    exact_mod_cast hD.detour hi w (by rw [Sym2.eq_swap];exact hn)

end
end FracDenom.Roads
