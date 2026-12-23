/-
Integer drawings with the next edge and an open segment for insertion.
-/
import FracDenom.AmplifierPieces
import FracDenom.HalfPlane

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam

def startPos : Fin 4 → ℤ × ℤ :=
  ![(0,0),(18,0),(9,12),(9,5)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem start_drawing :
    PlanarEmbed.IsStraightLineEmbedding (start ⊔ edge 0 1) (fun x => PlanarEmbed.intToReal (startPos x)) :=
  Halves.checked (by decide +kernel)

def singlePos : Fin 5 → ℤ × ℤ :=
  ![(0,0),(10,0),(5,4),(5,10),(7,5)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem single_drawing :
    PlanarEmbed.IsStraightLineEmbedding (single ⊔ edge 2 3) (fun x => PlanarEmbed.intToReal (singlePos x)) :=
  Halves.checked (by decide +kernel)

theorem single_span :
    Span (n := 3) (fun x => PlanarEmbed.intToReal (singlePos x)) (10 : ℤ) :=
  Halves.spans (w := 10) (by decide) rfl rfl (by decide)

def shortPos : Fin 13 → ℤ × ℤ :=
  ![(0,0),(84,0),(49,10),(39,2),(26,1),(37,1),(63,5),(65,5),(54,4),(36,4),(36,31),(42,84),(53,31)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem short_drawing :
    PlanarEmbed.IsStraightLineEmbedding (short ⊔ edge 10 11) (fun x => PlanarEmbed.intToReal (shortPos x)) :=
  Halves.checked (by decide +kernel)

theorem short_span :
    Span (n := 11) (fun x => PlanarEmbed.intToReal (shortPos x)) (84 : ℤ) :=
  Halves.spans (w := 84) (by decide) rfl rfl (by decide)

def branchedPos : Fin 20 → ℤ × ℤ :=
  ![(0,0),(88,0),(43,11),(32,3),(17,1),(19,1),(45,5),(58,5),(37,6),(28,5),(57,1),(50,2),(63,1),(42,2),(43,1),(27,1),(56,3),(35,33),(44,88),(52,33)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem branched_drawing :
    PlanarEmbed.IsStraightLineEmbedding (branched ⊔ edge 17 18) (fun x => PlanarEmbed.intToReal (branchedPos x)) :=
  Halves.checked (by decide +kernel)

theorem branched_span :
    Span (n := 18) (fun x => PlanarEmbed.intToReal (branchedPos x)) (88 : ℤ) :=
  Halves.spans (w := 88) (by decide) rfl rfl (by decide)

end FracDenom.Amplifier
