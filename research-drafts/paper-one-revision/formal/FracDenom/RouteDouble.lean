/-
Double the displacement from either end of the middle third.
The new count is read on the same anchor and the output list
may be prescribed in advance.
-/
import FracDenom.RouteLinks

namespace FracDenom.Exchange
open Excess Halves Balance Petal Rounded

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {X U V W Z : State Ω k} {rev : Bool}

def start (rev : Bool) (m : ℕ) := if rev then 2*m else m
def complement (rev : Bool) (m : ℕ) := if rev then m else 2*m

def average (rev : Bool) := if rev then mid else via lift mid

theorem average_rule (rev : Bool) : Sketch (average rev) 59 := by
  cases rev
  · exact lift_rule.via mid_rule
  exact mid_rule.grow (by decide)

theorem average_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : (average rev).holds false m X V W) :
    meet X V + complement rev m ≤ 2*meet X W := by
  cases rev
  · obtain ⟨Z,a,b,_⟩ := p
    have g := lift_le hn hk (X := X) (Y := V) (W := Z) a
    have h := mid_le hn hk (X := X) (Y := Z) (Z := W) b
    change meet X V + 2*m ≤ _
    omega
  exact mid_le hn hk p

theorem average_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hv : m ≤ meet X V ∧ meet X V ≤ 2*m)
    (hw : m ≤ meet X W ∧ meet X W ≤ 2*m)
    (e : meet X V + complement rev m = 2*meet X W) :
    (average rev).holds true m X V W := by
  cases rev
  · change meet X V + 2*m = _ at e
    obtain ⟨Z,a,b⟩ := lift_right hn hk X V hv
    exact ⟨Z,b,mid_fill hn hk hw (by omega) (by omega),trivial⟩
  change meet X V + m = _ at e
  exact mid_fill hn hk hw (by omega) (by omega)

def twice (rev : Bool) := node
  (node (side₂₃ .edge idle) (average rev) idle) cover idle

theorem twice_rule (rev : Bool) : Sketch (twice rev) 67 :=
  ((blank.second (by decide)).node (average_rule rev) blank).node cover_rule blank

theorem twice_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : (twice rev).holds false m X U Z) :
    2*meet X U ≤ meet X Z + start rev m := by
  obtain ⟨V,⟨W,⟨uw,_⟩,g,_⟩,f,_⟩ := p
  have a := cover_le hn hk f
  have b := average_le hn hk g
  have h : meet X U + meet X W ≤ k := Halves.room X W uw
  cases rev <;> simp only [complement,start,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem twice_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hu : m ≤ meet X U ∧ meet X U ≤ 2*m)
    (hz : m ≤ meet X Z ∧ meet X Z ≤ 2*m)
    (e : 2*meet X U = meet X Z + start rev m) :
    (twice rev).holds true m X U Z := by
  obtain ⟨V,f,v⟩ := fill_cover hn hk X Z hz
  obtain ⟨W,d,w⟩ := neighbor hn hk X U (v := 3*m-meet X U) (by omega) (by omega)
  refine ⟨V,⟨W,⟨d,trivial⟩,average_fill hn hk (by omega) (by omega) ?_,trivial⟩,f,trivial⟩
  cases rev <;> simp only [complement,start,Bool.false_eq_true,↓reduceIte] at * <;> omega

end FracDenom.Exchange
