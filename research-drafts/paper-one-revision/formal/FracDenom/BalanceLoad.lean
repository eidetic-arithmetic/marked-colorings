/-
Control the number of incidences at each point. Keeping the
three boundary budgets separate allows a later change of corners.
-/
import FracDenom.BalanceRequest

noncomputable section
namespace FracDenom.Balance

variable {scl : ℕ}

def fee (p x : Point) (i : ℕ) := if p = x then i else 0

structure Allow (B : Board) (E : Tasks) (x y z : Point) (i j k : ℕ) : Prop where
  old : ∀ p ∈ B.pts, load E p ≤ fee p x i + fee p y j + fee p z k
  new : ∀ p ∉ B.pts, load E p ≤ 15

variable {B C D G H : Board} {x y z w p : Point} {E F L : Tasks}
    {i j k a b c d e g l u v : ℕ} {f : Face x y z}

theorem Allow.swap (h : Allow B E x y z i j k) : Allow B E y x z j i k :=
  ⟨fun p hp => by rw [add_comm (fee p y _)]; exact h.old p hp,h.new⟩

theorem Allow.turn (h : Allow B E x y z i j k) : Allow B E x z y i k j :=
  ⟨fun p hp => by rw [add_right_comm]; exact h.old p hp,h.new⟩

theorem Allow.side (h : Allow B E x y z i j k) (ho : Open B f) (t : Test) :
    Allow B (⟨x,y,some t⟩::E) x y z (i+1) (j+1) k := by
  constructor
  · intro p hp
    rw [load_cons]
    have e := h.old p hp
    have h : x ≠ y := f.ne
    by_cases ex : p = x
    · subst p; simp [Request.use,fee,h] at e ⊢; omega
    by_cases ey : p = y
    · subst p; simp [Request.use,fee,h.symm] at e ⊢; omega
    simp [Request.use,fee,ex,ey] at e ⊢; omega
  intro p hp
  have ex : p ≠ x := fun e => hp (e.symm ▸ ho.left)
  have ey : p ≠ y := fun e => hp (e.symm ▸ ho.mid)
  simpa [load_cons,Request.use,ex,ey] using h.new p hp

theorem star_out (h : p ≠ w) :
    load (star x y z w) p = fee p x 1 + fee p y 1 + fee p z 1 := by
  simp [star,load,Request.use,fee,h,add_assoc]

theorem Allow.off (h : Allow B E x y z i j k) (hp : p ∈ B.pts)
    (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z) : load E p = 0 := by
  simpa [fee,hx,hy,hz] using h.old p hp

theorem Allow.attach (ho : Open B f) (t : Added B C f)
    (g₁ : Built scl C D E l) (g₂ : Built scl D G F u) (_g₃ : Built scl G H L v)
    (h₁ : Allow C E x y (center x y z) i j k)
    (h₂ : Allow D F x z (center x y z) a b c)
    (h₃ : Allow G L y z (center x y z) d e g)
    (lim : k+c+g+3 ≤ 15) :
    Allow B (star x y z (center x y z) ++ E ++ F ++ L) x y z
      (1+i+a) (1+j+d) (1+b+e) := by
  let w := center x y z
  have wc : w ∈ C.pts := by rw [t.eq]; simp [w]
  have wd := g₁.inc.subset wc
  have wg := g₂.inc.subset wd
  constructor
  · intro p hp
    have ne : p ≠ w := fun h => ho.fresh (show w ∈ B.pts from h ▸ hp)
    have hC := t.inc.subset hp
    have hD := g₁.inc.subset hC
    have hG := g₂.inc.subset hD
    have ht := h₁.old p hC
    have ht' := h₂.old p hD
    have ht'' := h₃.old p hG
    rw [load_append,load_append,load_append,star_out ne]
    have inc (r : Point) (i j : ℕ) :
        fee p r (1+i+j) = fee p r 1 + fee p r i + fee p r j := by
      by_cases he : p = r <;> simp [fee,he]
    rw [inc,inc,inc]
    have hz : fee p (center x y z) k = 0 ∧ fee p (center x y z) c = 0 ∧
        fee p (center x y z) g = 0 := by simp [fee,show p ≠ center x y z from ne]
    omega
  intro p hp
  rw [load_append,load_append,load_append]
  have px : p ≠ x := fun e => hp (e.symm ▸ ho.left)
  have py : p ≠ y := fun e => hp (e.symm ▸ ho.mid)
  have pz : p ≠ z := fun e => hp (e.symm ▸ ho.right)
  by_cases h : p = center x y z
  · subst p
    have l₁ := h₁.old _ wc
    have l₂ := h₂.old _ wd
    have l₃ := h₃.old _ wg
    simp [w,fee,px,py,pz] at l₁ l₂ l₃
    have he : load (star x y z (center x y z)) (center x y z) = 3 := by
      simp [star,load,Request.use]
    omega
  have nc : p ∉ C.pts := by rw [t.eq]; simp [hp,h]
  rw [(t.star (scl := scl)).fits.outside nc,zero_add]
  by_cases hd : p ∈ D.pts
  · rw [h₂.off hd px pz h,h₃.off (g₂.inc.subset hd) py pz h,add_zero,add_zero]
    exact h₁.new p nc
  rw [g₁.fits.outside hd,zero_add]
  by_cases hg : p ∈ G.pts
  · rw [h₃.off hg py pz h,add_zero]
    exact h₂.new p hd
  rw [g₂.fits.outside hg,zero_add]
  exact h₃.new p hg

end FracDenom.Balance
