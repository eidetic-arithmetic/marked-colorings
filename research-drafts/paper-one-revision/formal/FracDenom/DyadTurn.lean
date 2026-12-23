/-
Turn the halving cell around. Its output occupies the horizontal
extremes. Both the input and the output segments are available.
-/
import FracDenom.DyadContext
import FracDenom.DyadDegree
import FracDenom.HalfPlane
import FracDenom.HalfWidth

open SimpleGraph
namespace FracDenom.Dyad
open Seam Halves Excess PlanarEmbed

variable {n : ℕ}

theorem checked_two {E : List (Fin n × Fin n)} {h : ∀ i, (i,i) ∉ E}
    {i j u v : Fin n} {p : Fin n → ℤ × ℤ}
    (hc : checkIntEmbedding ((u,v)::(i,j)::E) p = true) :
    IsStraightLineEmbedding (drawing E h ⊔ edge i j ⊔ edge u v) (fun x => intToReal (p x)) := by
  apply isStraightLineEmbedding_of_intCheck _ _ _ hc
  intro x y g
  rcases g with (g|g)|g
  · rcases g with k|k <;> simp [k]
  · rcases ((edge_adj ..).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  rcases ((edge_adj ..).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

def turn : Fin 22 → Fin 22 :=
  ![2,3,0,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def turnedEdges : List (Fin 22 × Fin 22) :=
  [(2,6),(6,0),(2,7),(7,1),(3,8),(8,0),(3,9),(9,1),(0,4),(1,4),(2,5),(3,10),(10,4),(3,11),
  (11,4),(10,12),(12,13),(13,11),(0,14),(14,5),(0,15),(15,5),(14,16),(16,17),(17,15),(1,18),
  (18,5),(1,19),(19,5),(18,20),(20,21),(21,19)]

def turned : SimpleGraph (Fin 22) := drawing turnedEdges (by decide)
instance : DecidableRel turned.Adj := by unfold turned; infer_instance

theorem turn_turn : ∀ x, turn (turn x) = x := by decide +kernel

theorem turn_adj : Valid cell turned.Adj turn :=
  by_edges (fun _ _ a => SimpleGraph.Adj.symm a) (by decide +kernel)

theorem back_adj : Valid turned cell.Adj turn :=
  by_edges (fun _ _ a => SimpleGraph.Adj.symm a) (by decide +kernel)

theorem turn_survives : Theta.Survives turned := by
  intro z P step a b ha hb
  have h := cell_survives (turn z) (fun x => P (turn x))
    (fun i j hi hj k => step _ _ (fun he => hi (by rw [← he,turn_turn]))
      (fun he => hj (by rw [← he,turn_turn])) (turn_adj k))
    (turn a) (turn b) ((Function.Involutive.injective turn_turn).ne ha)
      ((Function.Involutive.injective turn_turn).ne hb)
  simpa only [turn_turn] using h

theorem turn_iff {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k d : ℕ}
    (hn : Fintype.card Ω = 2*k+d) (P Q A B : State Ω k) :
    step d A B P Q ↔
    ∃ F : Fin 22 → State Ω k, Valid turned apart F ∧ F 0 = P ∧ F 1 = Q ∧ F 2 = A ∧ F 3 = B := by
  rw [cell_iff hn]
  constructor
  · rintro ⟨F,h,h₁,h₂,h₃,h₄⟩
    exact ⟨F ∘ turn,fun _ _ a => h (back_adj a),h₃,h₄,h₁,h₂⟩
  · rintro ⟨F,h,h₁,h₂,h₃,h₄⟩
    exact ⟨F ∘ turn,fun _ _ a => h (turn_adj a),h₃,h₄,h₁,h₂⟩

def turnedPts : Fin 22 → ℤ × ℤ :=
  ![(0,0),(240,0),(120,80),(120,160),(120,240),(120,40),
    (60,40),(180,40),(60,80),(180,80),
    (114,200),(126,200),(118,200),(122,200),
    (60,14),(60,26),(60,18),(60,22),
    (180,14),(180,26),(180,18),(180,22)]

def turnedBags : List (List (Fin 22)) :=
  [[19,20,21],[18,19,20],[1,5,18,19],
   [15,16,17],[14,15,16],[0,5,14,15],
   [11,12,13],[10,11,12],[3,4,10,11],
   [1,3,9],[0,3,8],[1,2,7],[0,2,6],
   [0,1,2,5],[0,1,3,4],[0,1,2,3]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem turn_tile : Tile (n := 20) (turned ⊔ edge 2 3) :=
  ⟨by decide,survive_mono turn_survives (le_trans le_sup_left le_sup_left),
    ⟨_,_,checked_two (p := turnedPts) (by decide +kernel),
      spans (w := 240) (by decide) rfl rfl (by decide +kernel)⟩,
    ⟨turnedBags,by decide +kernel,check_edges (by decide +kernel) (by decide +kernel)⟩⟩

theorem turn_thin : Thin (n := 20) turned := by
  have h : ∀ i, checkDegree turnedEdges i ≤ 5 := by decide +kernel
  exact ⟨by decide,fun i => (Seam.degree _).trans (h i)⟩

end FracDenom.Dyad
