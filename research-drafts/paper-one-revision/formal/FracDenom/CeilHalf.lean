/-
The first count can go up to 3m. To accommodate an odd sum,
increase the second input of the addition by one. This is a
strong lower test obtained by shifting the bound zero.
-/
import FracDenom.CeilLift

namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m n : ℕ}
    {X Y Z : State Ω k} {P : Rule}

def unit : Rule := ⟨fun _ m A B _ => m ≤ meet A B⟩

theorem unit_rule : Sketch unit 9 := by
  have h := (constant (d := 1) (x := 0) (by decide)).raise
  obtain ⟨Q,p,f⟩ := h
  refine Scheme.edit ?_ p
  intro Ω _ _ k m hn hk A B C
  have e := f (j := m) (by simpa) (by simpa) A B C
  simpa [unit,Balance.cmp] using e

def mid := mean unit.turn

theorem mid_rule : Sketch mid 47 := mean_rule unit_rule.turn

theorem mid_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (s : mid.holds false m X Y Z) : meet X Y + m ≤ 2*meet X Z := by
  obtain ⟨U,f,g⟩ := mean_le hn hk s
  change m ≤ meet Y U at f
  rw [meet_comm Y X] at g
  omega

theorem mid_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hz : m ≤ meet X Z ∧ meet X Z ≤ 2*m)
    (h : meet X Z ≤ meet X Y) (g : meet X Y+m ≤ 2*meet X Z) :
    mid.holds true m X Y Z := by
  apply mean_fill hn hk hz ⟨h,by omega⟩ (y := 2*meet X Z-meet X Y)
    (by omega) (meet_comm Y X) rfl
  intro U e
  change m ≤ meet Y U
  omega

theorem round_rule (p : Sketch P n) : Sketch (via P mid) (n+48) := p.via mid_rule

theorem round_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (s : (via P mid).holds false m X Y Z) :
    ∃ W, P.holds false m X Y W ∧ meet X W + m ≤ 2*meet X Z := by
  obtain ⟨W,h,g,_⟩ := s
  exact ⟨W,h,mid_le hn hk g⟩

theorem round_fill {u : ℕ} (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hz : m ≤ meet X Z ∧ meet X Z ≤ 2*m)
    (hu : m ≤ u) (he : u+m ≤ 2*meet X Z ∧ 2*meet X Z ≤ u+m+1)
    (p : ∃ W, meet X W = u ∧ P.holds true m X Y W) :
    (via P mid).holds true m X Y Z := by
  obtain ⟨W,hw,f⟩ := p
  exact ⟨W,f,mid_fill hn hk hz (by omega) (by omega),trivial⟩

end FracDenom.Rounded
