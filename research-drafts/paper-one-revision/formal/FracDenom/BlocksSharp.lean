/-
Additivity up to the first excess at which two-name descent can cross a missing fold.
-/
import FracDenom.BlocksUpper
import FracDenom.BlocksMinima

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

theorem Cube.lower (p : Cube t d W) (m : Marking W) :
    t ≤ p.face.b + p.rot.face.b + p.rot.rot.face.b :=
  weight_lower (p.allowance m) (p.rot.allowance m.rot) (p.rot.rot.allowance m.rot.rot)
    p.room.wide ((add_comm ..).trans p.face.split) ((add_comm ..).trans p.rot.face.split)
    ((add_comm ..).trans p.rot.rot.face.split) (m.total.trans p.room.size)

theorem Cube.sharp (p : Cube t d W) :
    p.face.b + p.rot.face.b + p.rot.rot.face.b = t := by
  obtain ⟨m⟩ := classes W
  exact le_antisymm (p.upper m) (p.lower m)

end FracDenom.Blocks
