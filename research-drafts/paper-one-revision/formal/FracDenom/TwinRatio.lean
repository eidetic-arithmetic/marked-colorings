/-
Exact binary multiplication and two products with one common
integer input. No saturation of the image lattice is required.
-/
import FracDenom.TwinTimes

namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

variable {p q n t : ℕ}

theorem times_double (s : Sketch (times q) n) : Sketch (times (2*q)) (n+118) := by
  refine Scheme.edit ?_ (s.via (times_succ times_one))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨U,⟨u,_⟩,⟨v,_⟩,_⟩
    exact ⟨by rw [mul_assoc,← u,v],by simp⟩
  rintro ⟨e,h⟩
  obtain ⟨a,b⟩ := h rfl
  rw [mul_assoc] at e
  have c : q*gap X Y ≤ m := by omega
  have d : q*gap X Y ≤ k := by omega
  obtain ⟨U,w⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω) (Nat.sub_le k (q*gap X Y)) X
  have g : gap X U = q*gap X Y := by unfold gap at *; omega
  exact ⟨U,⟨g,fun _ => by omega⟩,⟨show gap X Z = (1+1)*gap X U by omega,
    fun _ => by omega⟩,trivial⟩

theorem binary (e : q ≤ 2^t) : Sketch (times q) (34+201*t) := by
  induction t generalizing q with
  | zero =>
    rw [pow_zero] at e
    rcases show q = 0 ∨ q = 1 by omega with rfl|rfl
    · exact times_zero.grow (by decide)
    exact times_one
  | succ t ih =>
    rw [pow_succ'] at e
    have r := times_double (ih (show q/2 ≤ 2^t by omega))
    by_cases g : q = 2*(q/2)
    · exact g.symm ▸ r.grow (by omega : 34+201*t+118 ≤ 34+201*(t+1))
    have l : q = 2*(q/2)+1 := by omega
    exact l.symm ▸ (times_succ r).grow (by omega : 34+201*t+118+83 ≤ 34+201*(t+1))

def ratio (p q : ℕ) : Rule :=
  ⟨fun b m X Y Z => ∃ h, gap X Y = p*h ∧ gap X Z = q*h ∧
    (b = true → h ≤ m ∧ p*h ≤ 2*m ∧ q*h ≤ 2*m)⟩

theorem ratio_rule (ep : p ≤ 2^t) (eq : q ≤ 2^t) :
    Sketch (ratio p q) (69+402*t) := by
  refine Scheme.grow (by omega)
    (Scheme.edit ?_ ((binary ep).turn.node (binary eq).turn blank))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨U,⟨u,_⟩,⟨v,_⟩,_⟩
    exact ⟨_,u,v,by simp⟩
  rintro ⟨h,u,v,w⟩
  obtain ⟨a,b,c⟩ := w rfl
  obtain ⟨U,r⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω) (Nat.sub_le k h) X
  have d : gap X U = h := by unfold gap; omega
  exact ⟨U,⟨show gap X Y = p*gap X U by rw [d,u],fun _ => by omega⟩,
    ⟨show gap X Z = q*gap X U by rw [d,v],fun _ => by omega⟩,trivial⟩

end FracDenom.Twin
