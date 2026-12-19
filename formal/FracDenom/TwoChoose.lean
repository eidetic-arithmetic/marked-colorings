/-
Choose a pair of distances in two integer intervals at once.
Both upper and lower endpoints have the required parity, and
each new distance is chosen at a lower endpoint or a triangle equality.
-/
import FracDenom.TwoRegions

namespace FracDenom.Two

variable {a b c n d l u r v : ℕ}

structure Bounds (n a b l u : ℕ) : Prop where
  order : l ≤ u
  low : Feasible n a b l
  high : Feasible n a b u

theorem Bounds.inside (h : Bounds n a b l u) {x : ℕ}
    (hl : l ≤ x) (hu : x ≤ u) (hp : x%2 = (a+b)%2) : Feasible n a b x :=
  ⟨h.low.left.trans (by omega),h.low.right.trans (by omega),
    hu.trans h.high.upper,(by have := h.high.space; omega),hp⟩

theorem choose_first (h : Bounds n a c l u) (g : Bounds n b c r v)
    (hd : Feasible n a b d) (h₁ : l ≤ d+v) (h₂ : r ≤ d+u)
    (h₃ : d ≤ u+v) (h₄ : d+l+r ≤ 2*n) :
    ∃ x, l ≤ x ∧ x ≤ u ∧ x%2 = (a+c)%2 ∧ r ≤ d+x ∧ d ≤ x+v ∧ x ≤ d+v ∧
      d+x+r ≤ 2*n := by
  have h₅ := hd.le
  have h₆ := g.low.le
  have h₇ := g.order
  have h₈ := h.order
  have hp := h.low.parity
  have hq := g.low.parity
  have hv := g.high.parity
  have ht := hd.parity
  refine ⟨max l (max (d-v) (r-d)),?_⟩
  omega

theorem choose_both (h : Bounds n a c l u) (g : Bounds n b c r v)
    (hd : Feasible n a b d) (h₁ : l ≤ d+v) (h₂ : r ≤ d+u)
    (h₃ : d ≤ u+v) (h₄ : d+l+r ≤ 2*n) :
    ∃ x y, l ≤ x ∧ x ≤ u ∧ r ≤ y ∧ y ≤ v ∧ Feasible n a c x ∧ Feasible n b c y ∧
      x ≤ y+d ∧ y ≤ x+d ∧ d ≤ x+y ∧ x+y+d ≤ 2*n := by
  obtain ⟨x,hl,hu,hx,ha,hb,hc,he⟩ := choose_first h g hd h₁ h₂ h₃ h₄
  have hf := h.inside hl hu hx
  have h₅ := hd.le
  have h₆ := hf.le
  have h₇ := g.order
  have hp := hd.parity
  have hq := g.low.parity
  let y := max r (max (d-x) (x-d))
  have hy : r ≤ y ∧ y ≤ v ∧ y%2 = (b+c)%2 ∧
      x ≤ y+d ∧ y ≤ x+d ∧ d ≤ x+y ∧ x+y+d ≤ 2*n := by
    unfold y; omega
  exact ⟨x,y,hl,hu,hy.1,hy.2.1,hf,g.inside hy.1 hy.2.1 hy.2.2.1,hy.2.2.2⟩

end FracDenom.Two
