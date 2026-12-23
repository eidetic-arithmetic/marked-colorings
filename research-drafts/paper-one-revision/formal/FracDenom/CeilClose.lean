/-
Close the affine inequality by disjointness. The sum at the
end can be strictly less than 3m, which matters on small palettes.
-/
import FracDenom.CeilMultiply

namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {p q B c r m a b v i h r' t : ℕ}

theorem close_bound (hq : 0 < q) (hp : p ≤ q) (hb : B ≤ q)
    (s : Due p q B (q-B) (q-p) m a v) (g : a+v ≤ 2*m) : q*a ≤ p*m := by
  unfold Due at s
  apply Nat.le_of_mul_le_mul_left _ hq
  linarith only [s,Nat.mul_le_mul_left (B*q) g,
    congrArg (B*m * ·) (Nat.sub_add_cancel hp),
    congrArg (q*a * ·) (Nat.sub_add_cancel hb),
    congrArg (p*m * ·) (Nat.sub_add_cancel hb)]

theorem close_room (hp : p ≤ q) (hb : B ≤ q)
    (s : Round p q B (q-B) (q-p) m a v) (f : AtFloor p q m a) :
    a+v ≤ m := by
  by_contra! g
  linarith only [s.2,Nat.mul_le_mul_left (B*q) g,Nat.mul_le_mul_left q f.1,
    congrArg (B*m * ·) (Nat.sub_add_cancel hp),
    congrArg (q*a * ·) (Nat.sub_add_cancel hb),
    congrArg (p*m * ·) (Nat.sub_add_cancel hb)]

def cut (p q B : ℕ) := node (side₂₃ .edge (evaluate p q B (q-B) (q-p))) idle idle

theorem cut_rule (hp : 0 < p) (h : p ≤ q) (hb : 2^i ≤ q) (hg : q < 2*2^i) :
    Sketch (cut p q (2^i)) (3+90*i) := by
  have r := multiply h (show q-2^i < 2^i by omega) (show q-p < q by omega) (last_residue h hb)
  exact ((r.second (by decide)).node blank blank).grow (by omega)

variable {Ω : Type} [DecidableEq Ω] {k : ℕ} {X Y Z : State Ω k}

theorem cut_le (hq : 0 < q) (hp : p ≤ q) (hb : B ≤ q) (hk : k = 3*m)
    (s : (cut p q B).holds false m X Y Z) : q*meet X Y ≤ (q+p)*m := by
  obtain ⟨W,⟨d,f⟩,_,_⟩ := s
  rw [add_mul]
  by_cases e : m ≤ meet X Y
  · have g : meet X Y + meet X W ≤ k := Halves.room X W d
    have ha := f (meet X Y-m) (by omega)
    have l := close_bound hq hp hb ha (by omega)
    rw [Nat.mul_sub] at l
    omega
  exact (Nat.mul_le_mul_left q (by omega : meet X Y ≤ m)).trans (Nat.le_add_right _ _)

theorem cut_fill [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hu : 0 < p) (hp : p ≤ q) (hb : B ≤ q) (hg : q < 2*B)
    (e : meet X Y = m+a) (ha : a ≤ m) (f : AtFloor p q m a) :
    (cut p q B).holds true m X Y Z := by
  obtain ⟨v,hv,g⟩ := exists_round (show 0 < q by omega)
    (show q-B < B by omega) (show q-p < q by omega) f
  have l := close_room hp hb g f
  obtain ⟨W,d,w⟩ := neighbor hn hk X Y (v := m+v) (by omega) (by omega)
  exact ⟨W,⟨d,a,v,ha,hv,f,g,e,w⟩,trivial,trivial⟩

end FracDenom.Rounded
