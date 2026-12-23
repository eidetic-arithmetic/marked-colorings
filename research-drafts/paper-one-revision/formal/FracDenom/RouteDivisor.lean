/-
Two triangles incident with the same temporary edge can
compare a multiple in opposite directions. A copy of the
terminal permits installing both inside one outer face.
-/
import FracDenom.RouteRead

namespace FracDenom.Exchange
open Excess Halves Balance Petal Rounded

variable {Ω : Type} [DecidableEq Ω] {k m q a t : ℕ}
    {X Y Z : State Ω k}

theorem copy_value (X : State Ω k) (h : k ≤ meet Y Z) : meet X Y = meet X Z := by
  have u := Dyad.triangle X Y Z
  have v := Dyad.triangle X Z Y
  rw [meet_comm Z Y] at v
  omega

def strip : Band := ⟨1,1,2,by decide,by decide,by decide⟩

def guarded (q : ℕ) := node strip.test (atLeast q).turn (side₁₃ (.low 3) idle)

theorem guarded_rule (hq : 0 < q) (h : q ≤ 2^t) :
    Sketch (guarded q) (87+122*t) := by
  have b : Sketch strip.test 60 := interval_rule strip (t := 0) (by decide)
  exact (b.node (atLeast_rule hq h).turn (blank.first (by decide))).grow (by omega)

theorem guarded_le (hk : k = 3*m) (g : (guarded q).holds false m X Z Y) :
    ∃ a, a ≤ m ∧ meet X Z = m+a ∧ q*a ≤ gap X Y := by
  obtain ⟨W,e,f,h,_⟩ := g
  have w := copy_value X (Y := Z) (Z := W) (hk ▸ h)
  change strip.atScale m (meet X Z) at e
  simp only [Band.atScale,strip,one_mul] at e
  have d : meet X W = m+(meet X Z-m) := by omega
  exact ⟨meet X Z-m,by omega,by omega,atLeast_le hk (by omega) d f⟩

variable [Fintype Ω]

theorem guarded_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (ha : a ≤ m) (e : meet X Z = m+a) (f : gap X Y = q*a) (h : q*a ≤ m) :
    (guarded q).holds true m X Z Y := by
  have z : strip.atScale m (meet X Z) := by simp only [Band.atScale,strip,one_mul]; omega
  exact ⟨Z,z,atLeast_fill hn hk ha e f h,
    show 3*m = meet Z Z by simp [meet,Z.property,hk],trivial⟩

theorem divisor (hq : 0 < q) (h : q ≤ 2^t) :
    Link (fun _ z => q ∣ z) (131+244*t) := by
  have c := ((guarded_rule hq h).turn.node (atMost_rule hq h).turn blank).second
    (t := .low 3) (by decide)
  refine ⟨_,(c.node blank blank).grow (by omega),?_⟩
  intro Ω _ _ k m hn hk X Y T
  constructor
  · rintro ⟨W,⟨w,Z,g,l,_⟩,_,_⟩
    obtain ⟨a,ha,e,u⟩ := guarded_le hk g
    have v := atMost_le hn hk ha e l
    have r := copy_value X (Y := Y) (Z := W) (by change 3*m ≤ meet Y W at w; omega)
    unfold gap at *
    exact ⟨a,by omega⟩
  rintro u ⟨a,f⟩
  have b : q*a ≤ m := f.symm.trans_le u
  have ha : a ≤ m := (Nat.le_mul_of_pos_left a hq).trans b
  obtain ⟨Z,e⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω) (by omega : m+a ≤ k) X
  exact ⟨Y,⟨show 3*m = meet Y Y by simp [meet,Y.property,hk],Z,
    guarded_fill hn hk ha e f b,atMost_fill hn hk ha e f b,trivial⟩,trivial,trivial⟩

end FracDenom.Exchange
