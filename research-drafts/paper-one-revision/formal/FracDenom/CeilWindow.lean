/-
An exact interval at every scale, including scales which clear
neither endpoint. Endpoints in these units range from zero to three.
-/
import FracDenom.CeilStrong

namespace FracDenom.Rounded
open Balance Excess Halves Petal

structure Band where
  q : ℕ
  x : ℕ
  y : ℕ
  pos : 0 < q
  sorted : x ≤ y
  bound : y ≤ 3*q

variable {q x y z m t : ℕ}

def Band.atScale (D : Band) (m z : ℕ) := D.x*m ≤ D.q*z ∧ D.q*z ≤ D.y*m

def Band.fits (D : Band) (m : ℕ) := ∃ z, D.atScale m z

def Band.bits (D : Band) := Nat.clog 2 D.q

def Band.test (D : Band) : Rule := ⟨fun _ m X Y _ => D.atScale m (meet X Y)⟩

theorem Band.cap {D : Band} (h : D.atScale m z) : z ≤ 3*m := by
  apply Nat.le_of_mul_le_mul_left _ D.pos
  have e := h.2.trans (Nat.mul_le_mul_right m D.bound)
  rwa [mul_assoc,mul_left_comm] at e

theorem complement (hq : 0 < q) (hz : z ≤ 3*m) :
    height q (3*q-y) m + z ≤ 3*m ↔ q*z ≤ y*m := by
  rw [← Nat.le_sub_iff_add_le hz,height_le hq,Nat.mul_sub,Nat.sub_mul,
    mul_left_comm q 3 m,mul_assoc 3 q m]
  have e := Nat.mul_le_mul_left q hz
  rw [mul_left_comm] at e
  omega

theorem interval_rule (D : Band) (ht : D.q ≤ 2^t) : Sketch D.test (60+180*t) := by
  obtain ⟨P,p,h⟩ := threshold D.pos ht (D.sorted.trans D.bound)
  obtain ⟨Q,q,g⟩ := threshold D.pos ht (Nat.sub_le (3*D.q) D.y)
  have f := p.node q.turn (blank.first (t := .edge) (by decide))
  refine Scheme.grow (by omega) (Scheme.edit ?_ f)
  intro Ω _ _ k m hn hk X Y T
  have e := complement D.pos (y := D.y) (m := m) (z := meet X Y)
    ((meet_le X Y).trans_eq hk)
  constructor
  · rintro ⟨W,u,v,d,_⟩
    have a : meet X Y + meet X W ≤ k := Halves.room X W d
    have b := (g hn hk X W T).1 v
    exact ⟨(height_le D.pos).mp ((h hn hk X Y W).1 u),e.mp (by omega)⟩
  rintro ⟨u,v⟩
  have b := e.mpr v
  have t := meet_le X Y
  obtain ⟨W,d,w⟩ := neighbor hn hk X Y (v := k-meet X Y) (by omega) (by omega)
  exact ⟨W,(h hn hk X Y W).2 ((height_le D.pos).mpr u),
    (g hn hk X W T).2 (show height D.q (3*D.q-D.y) m ≤ meet X W by omega),d,trivial⟩

theorem Band.sketch (D : Band) : Sketch D.test (60+180*D.bits) :=
  interval_rule D (Nat.le_pow_clog (by decide) _)

end FracDenom.Rounded
