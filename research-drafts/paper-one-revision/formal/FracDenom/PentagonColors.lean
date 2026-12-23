/-
The rotating three-letter coloring and all its rotations.
-/
import FracDenom.PentagonPatch

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}

def pick (z : ℕ) (i : Site) : Color :=
  let j := -(2*(z:Site))
  z + if i = j then 0 else if i = j-2 ∨ i = j-1 then 1 else 2

set_option maxHeartbeats 800000 in
theorem picker (z : ℕ) (i : Site) (c : Color) :
    c = pick z i ↔ sees (stage 0 z c) i := by
  have hh : ∀ (z : Site) (w : Color) (i : Site) (c : Color),
      (c = w + if i = -(2*z) then 0 else
        if i = -(2*z)-2 ∨ i = -(2*z)-1 then 1 else 2) ↔
        sees (tile z (c-w).val) i := by decide +kernel
  exact hh z z i c

theorem proper_pick (z : ℕ) (i : Site) : pick z i ≠ pick z (i+2) :=
  fun he => misses (stage 0 z (pick z i)) i
    ((picker z i _).mp rfl) ((picker z _ _).mp he)

theorem pick_shift (z : ℕ) (i : Site) : pick (z + 5*size 0) i = pick z i := by
  rw [picker,← stage_full 0 z _,← picker]

theorem moving (e : Slot a ≃ Name a) (z : ℕ) (i : Site) (u : Slot a) :
    e u ∈ (patch e i (pick z i)).val ↔ sees (small a z u) i := by
  rcases u with c|v
  · rw [active,picker,small]
  exact bin _ _ _ _

end FracDenom.Pentagon
