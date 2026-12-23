/-
Each generator can be an entire integer box. Coordinatewise
splitting into unit layers gives exactly its additive closure.
-/
import FracDenom.TrayInterval

namespace FracDenom.Tray

variable {I J : Type} {s t : ℕ} {z : J → ℕ}

abbrev Record (J : Type) := ℕ × (J → ℕ)
abbrev Table (J : Type) := AddSubmonoid (Record J)

structure Box (J : Type) where
  scale : ℕ
  low : J → ℕ
  high : J → ℕ
  pos : 0 < scale
  order : ∀ j, low j ≤ high j
  cap : ∀ j, high j ≤ scale

namespace Box

variable (B : Box J)

def column (j : J) := segment B.scale (B.low j) (B.high j)

def Has (z : J → ℕ) := ∀ j, B.low j ≤ z j ∧ z j ≤ B.high j

def point (v : ℕ) (z : J → ℕ) (hv : 0 < v) (hz : ∀ j, z j ≤ v) : Box J :=
  ⟨v,z,z,hv,fun _ => le_rfl,hz⟩

def above (v : ℕ) (z : J → ℕ) (hv : 0 < v) (hz : ∀ j, z j ≤ v) : Box J :=
  ⟨v,z,fun _ => v,hv,hz,fun _ => le_rfl⟩

theorem layers {S : Table J} (h : ∀ y, B.Has y → (B.scale,y) ∈ S)
    (hz : ∀ j, B.low j*t ≤ z j ∧ z j ≤ B.high j*t) : (B.scale*t,z) ∈ S := by
  induction t generalizing z with
  | zero =>
    have he : z = 0 := funext fun j => Nat.eq_zero_of_le_zero (by simpa using (hz j).2)
    rw [mul_zero,he]
    exact S.zero_mem
  | succ t ih =>
    simp only [Nat.mul_succ] at hz ⊢
    let a (j) := max (B.low j) (z j - B.high j*t)
    have hm (j) := Nat.mul_le_mul_right t (B.order j)
    have ha : B.Has a := by
      intro j
      have := hz j
      have := B.order j
      unfold a; omega
    have hd : ∀ j, a j ≤ z j := by
      intro j; have := hz j; unfold a; omega
    have hb (j) : B.low j*t ≤ (z-a) j ∧ (z-a) j ≤ B.high j*t := by
      rw [Pi.sub_apply]; unfold a; have := hz j; have := hm j; omega
    have hh := S.add_mem (ih hb) (h a ha)
    have he : (z-a)+a = z := funext fun j => Nat.sub_add_cancel (hd j)
    rw [Prod.mk_add_mk,he] at hh
    exact hh

theorem common [Nonempty J] {S : Table J} (h : ∀ y, B.Has y → (B.scale,y) ∈ S)
    (hz : ∀ j, B.column j s (z j)) : (s,z) ∈ S := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨t,rfl,-⟩ := hz j₀
  refine B.layers h fun j => ?_
  obtain ⟨u,he,hh⟩ := hz j
  rwa [← Nat.eq_of_mul_eq_mul_left B.pos he]

end Box

variable (B : I → Box J)

def generators : Set (Record J) := {p | ∃ i, p.1 = (B i).scale ∧ (B i).Has p.2}

def span : Table J := AddSubmonoid.closure (generators B)

theorem basic (i : I) (h : (B i).Has z) : ((B i).scale,z) ∈ span B :=
  AddSubmonoid.subset_closure ⟨i,rfl,h⟩

end FracDenom.Tray
