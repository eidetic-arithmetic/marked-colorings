/-
Twofold and ordinary colorings after omissions in the nine-position graph.
-/
import FracDenom.PlaneJumpTest

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


set_option maxHeartbeats 3800000

def pairs : List Pair :=
  [(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]

lemma in_pairs {i j : Fin 9} (h : 2 ≤ i) (k : i < j) : (i,j) ∈ pairs := by
  revert k h
  decide +revert +kernel

theorem two_out (e : Pair) (h : e ∈ pairs) :
    admits (outside [e.1,e.2]) 2 7 := by
  unfold pairs at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨![{1,3},{0,2},{2,6},{1,5},{1,4},{2,5},{3,5},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{2,3},{0,1},{1,6},{0,4},{0,6},{1,5},{2,3},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{2,3},{0,1},{3,6},{1,4},{2,4},{3,5},{3,5},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{0,1},{2,3},{3,6},{3,4},{0,1},{2,5},{3,5},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{2,3},{0,1},{3,4},{0,1},{2,3},{4,5},{4,5},{3,5},{4,5}],by decide +kernel⟩
  · exact ⟨![{2,3},{0,1},{2,3},{4,5},{4,5},{0,1},{2,3},{4,5},{4,5}],by decide +kernel⟩
  · exact ⟨![{1,3},{0,2},{0,1},{1,3},{2,3},{2,5},{3,5},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{0,3},{1,2},{1,2},{3,6},{0,4},{1,2},{3,5},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{1,3},{0,2},{0,3},{1,3},{1,4},{2,5},{3,6},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{2,3},{0,1},{0,1},{4,5},{2,3},{4,5},{4,5},{2,3},{4,5}],by decide +kernel⟩
  · exact ⟨![{0,2},{1,5},{0,5},{1,4},{4,6},{1,3},{2,3},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{0,3},{1,2},{0,2},{1,4},{2,3},{4,6},{3,5},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{0,3},{1,2},{0,3},{1,4},{2,6},{2,5},{3,4},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{0,1},{2,3},{0,1},{2,3},{4,5},{4,5},{4,5},{2,3},{4,5}],by decide +kernel⟩
  · exact ⟨![{0,2},{1,5},{0,5},{4,6},{0,4},{1,3},{2,3},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{2,3},{0,4},{0,3},{1,4},{1,2},{2,6},{3,4},{5,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{1,3},{0,4},{3,4},{0,2},{1,2},{1,2},{5,6},{3,4},{5,6}],by decide +kernel⟩
  · exact ⟨![{4,5},{0,1},{0,1},{2,3},{2,3},{4,5},{4,5},{2,3},{4,5}],by decide +kernel⟩
  · exact ⟨![{1,3},{0,4},{3,4},{0,2},{1,2},{5,6},{3,5},{4,6},{5,6}],by decide +kernel⟩
  · exact ⟨![{0,1},{4,5},{0,1},{2,3},{2,3},{4,5},{0,1},{2,3},{4,5}],by decide +kernel⟩
  · exact ⟨![{0,6},{4,5},{0,5},{1,3},{1,3},{2,4},{2,6},{3,4},{5,6}],by decide +kernel⟩

theorem one_out (i : Fin 9) (h : i ∈ [7,8]) : admits (outside [i]) 2 7 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨![{0,3},{1,2},{0,1},{2,4},{3,4},{5,6},{5,6},{3,4},{5,6}],by decide +kernel⟩
  · exact ⟨![{0,3},{1,2},{0,1},{5,6},{5,6},{2,4},{3,4},{5,6},{5,6}],by decide +kernel⟩

theorem three_out (i : Fin 9) (h : i ∈ [2,3,4,5,6]) : admits (outside [i,7,8]) 1 3 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨![{2},{0},{1},{1},{1},{0},{2},{1},{2}],by decide +kernel⟩
  · exact ⟨![{0},{2},{2},{2},{0},{1},{1},{2},{2}],by decide +kernel⟩
  · exact ⟨![{2},{1},{2},{1},{2},{0},{0},{1},{2}],by decide +kernel⟩
  · exact ⟨![{1},{0},{0},{2},{2},{0},{1},{1},{2}],by decide +kernel⟩
  · exact ⟨![{0},{2},{0},{1},{1},{2},{1},{1},{2}],by decide +kernel⟩

end FracDenom.PlaneJump
