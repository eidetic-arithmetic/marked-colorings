/-
Increase a count between m and 2m by m without changing the
anchor. The new list can be chosen after the old one or before it.
-/
import FracDenom.CeilInside

open Finset
namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m u n : ℕ}
    {X Y R W : State Ω k} {P : Rule}

theorem total_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (d : apart R W)
    (hr : meet X R ≤ 2*m) (h : meet X R + meet X W = 3*m) :
    inside.holds true m X R W := by
  have he := join_count X.val d
  unfold meet at h hr
  have e : X.val ∩ (R.val ∪ W.val) = X.val :=
    eq_of_subset_of_card_le inter_subset_left (by rw [X.property,he,h,hk])
  apply inside_fill hn hk d (inter_eq_left.mp e)
  have h₀ := card_sdiff_add_card_inter R.val X.val
  rw [R.property,inter_comm] at h₀
  omega

def lift := via (upper 2 1 0) inside

theorem lift_rule : Sketch lift 11 := (high (by decide) rfl).via inside_rule

theorem lift_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (s : lift.holds false m X Y W) : meet X Y + m ≤ meet X W := by
  obtain ⟨R,⟨_,h,_⟩,g,_⟩ := s
  have hu := inside_le hn hk g X
  have e : meet X X = k := by simp [meet,X.property]
  change meet X Y + meet X R ≤ 2*m at h
  omega

theorem lift_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (d : apart Y R) (e : apart R W) (hl : m ≤ meet X Y)
    (he : meet X Y + meet X R = 2*m) (hw : meet X Y + m = meet X W) :
    lift.holds true m X Y W :=
  ⟨R,⟨d,he,fun _ => by omega⟩,total_fill hn hk e (by omega) (by omega),trivial⟩

theorem lift_right (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (X Y : State Ω k)
    (h : m ≤ meet X Y ∧ meet X Y ≤ 2*m) :
    ∃ W, meet X W = meet X Y+m ∧ lift.holds true m X Y W := by
  obtain ⟨R,d,e⟩ := neighbor hn hk X Y (v := 2*m-meet X Y) (by omega) (by omega)
  obtain ⟨W,g,t⟩ := neighbor hn hk X R (v := meet X Y+m) (by omega) (by omega)
  exact ⟨W,t,lift_fill hn hk d g h.1 (by omega) t.symm⟩

theorem lift_left (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (X W : State Ω k)
    (h : m ≤ u ∧ u ≤ 2*m) (hw : meet X W = u+m) :
    ∃ Y, meet X Y = u ∧ lift.holds true m X Y W := by
  obtain ⟨R,d,e⟩ := neighbor hn hk X W (v := 2*m-u) (by omega) (by omega)
  obtain ⟨Y,g,t⟩ := neighbor hn hk X R (v := u) (by omega) (by omega)
  exact ⟨Y,t,lift_fill hn hk (sym _ _ g) (sym _ _ d) (by omega) (by omega) (by omega)⟩

theorem plus_rule (p : Sketch P n) : Sketch (via P lift) (n+12) := p.via lift_rule

theorem plus_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (s : (via P lift).holds false m X Y W) :
    ∃ U, P.holds false m X Y U ∧ meet X U + m ≤ meet X W := by
  obtain ⟨U,h,g,_⟩ := s
  exact ⟨U,h,lift_le hn hk g⟩

theorem plus_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (h : m ≤ u ∧ u ≤ 2*m)
    (f : ∀ U, meet X U = u → P.holds true m X Y U) :
    ∀ W, meet X W = u+m → (via P lift).holds true m X Y W := by
  intro W hw
  obtain ⟨U,g,b⟩ := lift_left hn hk X W h hw
  exact ⟨U,f U g,b,trivial⟩

end FracDenom.Rounded
