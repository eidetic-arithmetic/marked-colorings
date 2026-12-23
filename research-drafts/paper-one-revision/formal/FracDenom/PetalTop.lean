/-
To halve the distance to 2m, use 2m as the first input to the
mean, and put the old two-terminal lower bound in its second
input. No division is needed in the construction of the lists.
-/
import FracDenom.PetalClose

namespace FracDenom.Petal
open Balance Excess Halves

variable {d x y n i t B : ℕ} {q : Bool}

theorem Lower.grow (h : Lower d x q n) (e : n ≤ i) : Lower d x q i := by
  obtain ⟨P,p,h⟩ := h
  exact ⟨P,p.grow e,h⟩

theorem constant (hx : x ≤ 3) : Lower d (x*d) true 1 := by
  refine ⟨_,blank.side (t := .low x) hx,?_⟩
  intro Ω _ _ k j hn hk X Y Z
  rw [mul_assoc]
  exact ⟨fun s => s.1,fun s => ⟨s,trivial⟩⟩

theorem choose {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k u : ℕ}
    (hn : 2*k ≤ Fintype.card Ω) (X : State Ω k) (hu : u ≤ k) :
    ∃ A : State Ω k, meet X A = u := by
  obtain ⟨R,_,er,he⟩ := take_in (S := Finset.univ) (A := X.val) (a := u) (b := k)
    hu (by rw [Finset.inter_univ,X.property]; omega)
    (by rw [Finset.inter_univ,X.property,Finset.card_univ]; omega)
  exact ⟨⟨R,er⟩,he⟩

theorem Lower.up (h : Lower d x true n) (hy : d ≤ y ∧ y ≤ 2*d) (e : 2*d+x = 2*y) :
    Lower d y true (n+40) := by
  obtain ⟨P,p,h⟩ := h
  have g := ((mean_rule p.turn).side (t := .low 2) (by decide)).turn
  refine ⟨_,(g.node blank blank).grow (by omega),?_⟩
  intro Ω _ _ k j hn hk X Y Z
  have eq : 2*(d*j)+x*j = 2*(y*j) := by rw [← mul_assoc,← add_mul,e,mul_assoc]
  constructor
  · rintro ⟨A,⟨ha,u⟩,_⟩
    have ha' : 2*(d*j) ≤ meet X A := ha
    obtain ⟨U,t,r⟩ := mean_le hn hk u
    rw [meet_comm A X] at r
    have l := (h hn hk A U X).1 t
    omega
  intro v
  have l : d*j ≤ y*j := Nat.mul_le_mul_right j hy.1
  have r : y*j ≤ 2*(d*j) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right j hy.2
  obtain ⟨A,ha⟩ := choose (by omega : 2*k ≤ _) X (show 2*(d*j) ≤ k by omega)
  refine ⟨A,⟨ha.symm,?_⟩,trivial,trivial⟩
  apply mean_fill hn hk ⟨l,r⟩ ⟨r,by omega⟩ eq ((meet_comm A X).trans ha) (Eq.symm v)
  intro U hu
  exact (h hn hk A U X).2 hu.symm

theorem retreat (h : Lower d (2*d-2^i) true n) (hi : 2^i ≤ d) :
    Lower d (2*d-1) true (n+40*i) := by
  induction i generalizing n with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ'] at h hi
    have g := h.up (y := 2*d-2^i) (by omega) (by omega)
    exact (ih g (by omega)).grow (by omega)

theorem top (hd : 0 < d) (ht : d ≤ 2^t) :
    Lower d (2*d-1) true (35+80*t) := by
  let i := Nat.log 2 d
  have hi : 2^i ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hl : d < 2*2^i := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _
  have hv : i ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hi.trans ht)
  have g := initial (t := i) (c := d-2^i) (by omega)
  rw [show 2^i+2*(d-2^i) = 2*d-2^i by omega,Nat.add_sub_of_le hi] at g
  exact (retreat g hi).grow (by omega)

end FracDenom.Petal
