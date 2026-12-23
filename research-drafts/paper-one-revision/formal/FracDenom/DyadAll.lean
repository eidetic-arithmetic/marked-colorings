/-
Four translates of the sum of two central intervals cover the
entire overlap range. At the two end values we use the same rule.
-/
import FracDenom.DyadGrid

namespace FracDenom.Dyad

variable {s r x y n t : ℕ}

theorem two_parts (h : 44*r ≤ s) (hl : 10*s ≤ y+80*r) (hu : y+80*r ≤ 14*s) :
    ∃ u v, 5*s ≤ u+40*r ∧ u+40*r ≤ 7*s ∧ 5*s ≤ v+40*r ∧ v+40*r ≤ 7*s ∧ u+v = y := by
  let u := min (7*s-40*r) (y-(5*s-40*r))
  exact ⟨u,y-u,by unfold u; omega⟩

theorem combine (h : 44*r ≤ s)
    (f : ∀ u, 5*s ≤ u+40*r → u+40*r ≤ 7*s → Code (4*s) (4*r) u n)
    (hx : x ≤ 12*s+4*r) : Code (4*s) (4*r) x (2*n+10) := by
  have build (y) (hl : 10*s ≤ y+80*r) (hu : y+80*r ≤ 14*s) :
      ∃ u v, Code (4*s) (4*r) u n ∧ Code (4*s) (4*r) v n ∧ u+v = y ∧
        u ≤ 8*s ∧ v ≤ 8*s := by
    obtain ⟨u,v,h₁,h₂,h₃,h₄,e⟩ := two_parts h hl hu
    exact ⟨u,v,f u h₁ h₂,f v h₃ h₄,e,by omega,by omega⟩
  by_cases a : x+84*r ≤ 2*s
  · obtain ⟨u,v,g,k,e,_⟩ := build (x+12*s+4*r) (by omega) (by omega)
    exact (g.series k (z := x) (by omega)).grow (by omega)
  by_cases b : x+84*r ≤ 6*s
  · obtain ⟨u,v,g,k,e,hu,hv⟩ := build (x+8*s+4*r) (by omega) (by omega)
    have g' := g.shift (y := u+4*s) rfl (by omega)
    exact (g'.series k (z := x) (by omega)).grow (by omega)
  by_cases c : x+84*r ≤ 10*s
  · obtain ⟨u,v,g,k,e,hu,hv⟩ := build (x+4*s+4*r) (by omega) (by omega)
    have g' := g.shift (y := u+4*s) rfl (by omega)
    have k' := k.shift (y := v+4*s) rfl (by omega)
    exact (g'.series k' (z := x) (by omega)).grow (by omega)
  obtain ⟨u,v,g,k,e,hu,hv⟩ := build (x+4*r) (by omega) (by omega)
  have g' := g.shift (y := u+4*s) rfl (by omega)
  have k' := k.shift (y := v+4*s) rfl (by omega)
  have b' := g'.series k' (z := x-4*s) (by omega)
  exact (b'.shift (y := x) (by omega) (by omega)).grow (by omega)

theorem every_count (h : 44*r ≤ s) (hs : 0 < s) (hw : s*s ≤ 2^t)
    (hg : Grid s r (2^t)) (hx : x ≤ 12*s+4*r) :
    Code (4*s) (4*r) x (592+180*t) :=
  (combine h (fun _ => interval h hs hw hg) hx).grow (by omega)

theorem grid_pow (hs : 0 < s) (hr : Nat.Coprime s r) (u : ℕ)
    (hu : s*2^u ≤ 2^t) : Grid (s*2^u) (r*2^u) (2^(2*t)) := by
  have h : 2^u ≤ (2:ℕ)^t := (show 2^u ≤ s*2^u by
    simpa using Nat.mul_le_mul_right (2^u) hs).trans hu
  have ht : u ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  apply (Grid.of_coprime hs hr (2^(2*t-u))).scale (by positivity)
  rw [← pow_add,Nat.sub_add_cancel (by omega)]

theorem reduced_count (h : 44*r ≤ s) (hs : 0 < s) (hr : Nat.Coprime s r)
    (u : ℕ) (hu : s*2^u ≤ 2^t) (hx : x ≤ 12*(s*2^u)+4*(r*2^u)) :
    Code (4*(s*2^u)) (4*(r*2^u)) x (592+360*t) := by
  have h₀ := grid_pow hs hr u hu
  have h₁ : 44*(r*2^u) ≤ s*2^u := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h
  have h₂ : s*2^u*(s*2^u) ≤ 2^(2*t) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul hu hu
  exact (every_count h₁ (by positivity) h₂ h₀ hx).grow (by omega)

end FracDenom.Dyad
