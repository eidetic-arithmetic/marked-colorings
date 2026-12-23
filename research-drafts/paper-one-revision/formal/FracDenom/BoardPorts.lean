/-
The Boolean axis is false for horizontal links and true for vertical ones.
The Boolean side is true at the sending end of a link (east or north).
-/
import FracDenom.BoardTile
import FracDenom.Fold
import FracDenom.Split

namespace FracDenom.Board

def ax {T : Type} (d : Bool) (x : T × T) : T := if d then x.2 else x.1

lemma axes {T : Type} (d : Bool) {x y : T × T}
    (h : ax d x = ax d y) (h' : ax (!d) x = ax (!d) y) : x = y := by
  cases d
  · exact Prod.ext h h'
  · exact Prod.ext h' h

namespace Tile

def send (d : Bool) : Pin := if d then V else H
def receive (d : Bool) : Pin := if d then S else W

def pin (d side : Bool) : Fin 2 → Pin :=
  if d then (if side then north else south) else (if side then east else west)

def offset : Fin 2 → ℤ := ![-380, 380]

lemma offset_inj {i j : Fin 2} (h : offset i = offset j) : i = j := by
  revert i j; decide

lemma offset_range (i : Fin 2) : -380 ≤ offset i ∧ offset i ≤ 380 := by
  revert i; decide

lemma pin_inj {d s d' s' : Bool} {i j : Fin 2} (h : pin d s i = pin d' s' j) :
    d = d' ∧ s = s' ∧ i = j := by
  revert d s d' s' i j; decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inside (d : Bool) (v : Pin) :
    (-1000 : ℤ) ≤ ax d (coords v) ∧ ax d (coords v) ≤ 1000 := by
  revert d v; decide +kernel

theorem port (d side : Bool) (i : Fin 2) :
    ax d (coords (pin d side i)) = (if side then 1000 else -1000) ∧
    ax (!d) (coords (pin d side i)) = offset i := by
  revert d side i; decide +kernel

private def core : Pin → List Pin :=
  ![[1, 2, 3, 4], [7, 0, 3, 2], [7, 1, 0, 6], [1, 0, 5, 4], [3, 0, 5, 6],
   [3, 4], [2, 4], [12, 11, 1, 2], [10, 9, 11, 12], [10, 14, 8, 11],
   [13, 8, 9, 14], [8, 12, 9, 7], [13, 8, 7, 11], [10, 12], [10, 19, 9, 18],
   [19, 16, 18, 17], [15, 17, 18, 21], [20, 15, 16, 21], [19, 14, 15, 16], [20, 14, 15, 18],
   [146, 17, 19, 80], [17, 16, 95, 144], [26, 24, 23, 25], [24, 22, 25, 29], [28, 22, 23, 29],
   [26, 27, 22, 23], [28, 22, 25, 27], [26, 25], [144, 102, 24, 26], [24, 23, 34, 33],
   [34, 31, 33, 32], [30, 32, 33, 36], [35, 30, 31, 36], [34, 29, 30, 31], [35, 29, 30, 33],
   [126, 148, 32, 34], [32, 31, 41, 40], [40, 41, 38, 39], [40, 37, 39, 43], [38, 37, 43, 42],
   [36, 37, 38, 41], [36, 40, 37, 42], [41, 39], [38, 39], [46, 45, 47, 48],
   [46, 51, 44, 47], [50, 44, 45, 51], [44, 48, 45, 49], [50, 44, 47, 49], [48, 156, 47, 149],
   [120, 46, 48, 134], [56, 55, 46, 45], [54, 53, 55, 56], [54, 58, 52, 55], [57, 52, 53, 58],
   [52, 56, 53, 51], [57, 51, 52, 55], [145, 54, 56], [158, 54, 53, 159], [60, 61, 62, 63],
   [66, 59, 62, 61], [66, 60, 59, 65], [60, 59, 64, 63], [59, 62, 65, 64], [62, 63, 145, 112],
   [61, 150, 63, 88], [70, 71, 60, 61], [69, 68, 70, 71], [73, 69, 67, 70], [73, 67, 68, 72],
   [68, 67, 66, 71], [67, 70, 72, 66], [69, 71, 147], [160, 161, 68, 69], [75, 76, 77, 78],
   [81, 74, 77, 76], [81, 74, 75, 80], [75, 74, 79, 78], [74, 77, 80, 79], [77, 78, 111, 152],
   [20, 76, 78, 95], [86, 85, 75, 76], [84, 83, 85, 86], [84, 88, 82, 85], [87, 82, 83, 88],
   [82, 86, 83, 81], [87, 82, 81, 85], [146, 150, 84, 86], [65, 84, 83], [91, 90, 92, 93],
   [91, 96, 89, 92], [95, 89, 90, 96], [89, 90, 93, 94], [95, 89, 92, 94], [93, 92, 142, 103],
   [80, 21, 91, 93], [91, 153, 90], [99, 98, 100, 101], [104, 99, 97, 100], [103, 104, 97, 98],
   [97, 98, 101, 102], [103, 97, 100, 102], [101, 100, 28, 127], [94, 144, 99, 101], [142, 98, 99, 154],
   [107, 106, 108, 109], [112, 107, 105, 108], [112, 105, 106, 111], [105, 106, 109, 110], [111, 105, 108, 110],
   [109, 108, 119, 143], [79, 107, 109, 152], [64, 145, 106, 107], [115, 114, 116, 117], [115, 113, 120, 116],
   [119, 113, 114, 120], [113, 117, 114, 118], [119, 113, 116, 118], [117, 116, 134, 155], [110, 115, 117, 141],
   [115, 50, 114], [123, 122, 124, 125], [123, 128, 121, 124], [127, 121, 122, 128], [121, 122, 125, 126],
   [127, 121, 124, 126], [125, 124, 35, 148], [155, 102, 123, 125], [133, 123, 122, 132], [133, 130, 132, 131],
   [129, 131, 132, 135], [134, 129, 130, 135], [133, 129, 128, 130], [134, 128, 129, 132], [118, 50, 131, 133],
   [131, 130, 156], [138, 137, 139, 140], [143, 138, 136, 139], [143, 136, 137, 142], [137, 136, 141, 140],
   [136, 139, 142, 141], [139, 140, 119, 154], [138, 94, 104, 140], [153, 110, 137, 138], [21, 28, 103],
   [64, 57, 112], [147, 151, 20, 87], [72, 146, 151], [126, 157, 149, 35], [49, 157, 148],
   [151, 65, 87], [147, 146, 150], [79, 111, 153], [152, 96, 143], [141, 104, 155],
   [154, 118, 127], [135, 49, 157], [156, 148, 149], [58, 159], [158, 58],
   [73, 161], [73, 160], [163], [162]]

private def nbr (o : Op) (u : Pin) : List Pin :=
  core u ++ match o with
  | .free => []
  | .conflict => if u = H then [V] else if u = V then [H] else []
  | .tie => if u = H ∨ u = V then [162,163] else if u = 162 ∨ u = 163 then [H,V] else []

private lemma contains (o : Op) :
    (edges o).all fun e => (nbr o e.1).contains e.2 && (nbr o e.2).contains e.1 := by
  cases o <;> decide +kernel

private lemma neighbor_le (o : Op) (u : Pin) :
    ((graph o).neighborSet u).ncard ≤ (nbr o u).length := by
  have h := List.all_eq_true.mp (contains o)
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  refine (ncard_le_finset (S := (nbr o u).toFinset) ?_).trans (List.toFinset_card_le _)
  intro v hv
  change (graph o).Adj u v at hv
  rw [Finset.mem_coe, List.mem_toFinset]
  rcases hv.2 with hv | hv
  · exact (h (u,v) hv).1
  · exact (h (v,u) hv).2

theorem degree (o : Op) : DegLE (graph o) 4 := by
  intro v
  refine (neighbor_le o v).trans ?_
  cases o <;> revert v <;> decide +kernel

theorem port_degree (o : Op) (d side : Bool) (i : Fin 2) :
    ((graph o).neighborSet (pin d side i)).ncard ≤ 2 := by
  refine (neighbor_le o _).trans ?_
  cases o <;> revert d side i <;> decide +kernel

theorem triangular (o : Op) (d : Bool) : TriangleAt (graph o) (send d) := by
  suffices h : TriangleAt (graph .free) (send d) by
    obtain ⟨u,v,h1,h2,h3⟩ := h
    exact ⟨u,v,base_sub o h1,base_sub o h2,base_sub o h3⟩
  cases d
  · exact ⟨25,26,by decide +kernel⟩
  · exact ⟨3,4,by decide +kernel⟩

end Tile
end FracDenom.Board
