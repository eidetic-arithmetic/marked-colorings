/-
All three operations obey the same boundary condition.
-/
import FracDenom.AmplifierFrame
import FracDenom.AmplifierPlane
import FracDenom.AmplifierBags

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
open PlanarEmbed Theta
variable {w D : ℕ}

theorem start_frame (hw : 3 ≤ w) (hD : 3 ≤ D) : Frame start 0 1 w D := by
  have hd : ∀ i, checkDegree startEdges i ≤ 3 := by decide
  exact ⟨by decide,by decide,by decide,⟨0,2,3,by decide,by decide,by decide⟩,start_intact,
    fun i => (Seam.degree i).trans ((hd i).trans hD),
    (Seam.degree _).trans (by decide),(Seam.degree _).trans (by decide),⟨_,start_drawing⟩,
    (Last.trivial start 0 1 (w := w) (by rw [Fintype.card_fin]; omega)).path.width,
    Last.trivial _ _ _ (by rw [Fintype.card_fin]; omega)⟩

theorem single_block (hw : 3 ≤ w) (hD : 4 ≤ D) : Block (n := 3) single 2 3 w D := by
  have hd : ∀ i, checkDegree singleEdges i ≤ 4 := by decide
  refine ⟨by decide,by decide,by decide,by decide,single_intact,
    fun i => (Seam.degree i).trans ((hd i).trans hD),
    (Nat.add_le_add_left (Seam.degree _) _).trans (le_trans (by decide) hD),
    (Nat.add_le_add_left (Seam.degree _) _).trans (le_trans (by decide) hD),
    (Seam.degree _).trans (by decide),(Seam.degree _).trans (by decide),
    ⟨_,_,single_drawing,single_span⟩,?_,single_path.weaken (by omega)⟩
  intro V G a b e h
  refine Seam.width e h (B := singleBags) ?_ (check_edges (by decide) (by decide))
  simp only [ok,singleBags,List.length_cons,List.length_nil,
    decide_eq_true (show 0+1+1+1+1 ≤ w+1 by omega),
    decide_eq_true (show 0+1+1+1 ≤ w+1 by omega)]
  decide

theorem short_block : Block (n := 11) short 10 11 3 5 := by
  have hd : ∀ i, checkDegree shortEdges i ≤ 5 := by decide +kernel
  exact ⟨by decide,by decide,by decide,by decide,short_intact,
    fun i => (Seam.degree i).trans (hd i),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Seam.degree _).trans (by decide),(Seam.degree _).trans (by decide),
    ⟨_,_,short_drawing,short_span⟩,fun e => short_width e,short_path⟩

theorem branched_block : Block (n := 18) branched 17 18 4 4 := by
  have hd : ∀ i, checkDegree branchedEdges i ≤ 4 := by decide +kernel
  exact ⟨by decide,by decide,by decide,by decide,branched_intact,
    fun i => (Seam.degree i).trans (hd i),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Seam.degree _).trans (by decide),(Seam.degree _).trans (by decide),
    ⟨_,_,branched_drawing,branched_span⟩,fun e => branched_width e,branched_path⟩

end FracDenom.Amplifier
