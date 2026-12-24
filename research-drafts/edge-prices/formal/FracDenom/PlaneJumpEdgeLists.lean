/-
Four folds on fifteen names, and three on eleven after each essential edge deletion.
-/
import FracDenom.PlaneJumpTest

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


set_option maxHeartbeats 3600000

theorem all_lists : admits positions 4 15 :=
  ⟨![{0,1,5,7},{2,3,4,6},{0,1,2,3},{4,8,9,10},{5,8,9,10},{6,11,12,13},{7,11,12,13},{8,9,10,14},{11,12,13,14}],by decide +kernel⟩

theorem both_deleted : admits (without [(2,7),(2,8)]) 3 11 :=
  ⟨![{0,3,5},{1,2,4},{0,1,10},{2,6,7},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩

theorem one_deleted (e : Pair) (h : e ∈ essential.tail) : admits (without [e]) 3 11 := by
  change e ∈ [(0,3),(0,5),(0,7),(0,8),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(3,5),(3,8),(4,6),(4,8),(5,7),(6,7)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨![{0,3,5},{1,2,4},{0,1,2},{3,6,7},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,4,5},{1,2,3},{0,1,2},{3,6,7},{4,6,7},{5,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{1,2,5},{0,3,4},{1,2,3},{4,6,7},{5,6,7},{8,9,10},{8,9,10},{5,6,7},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,8,9},{1,2,4},{0,1,2},{5,6,7},{5,6,7},{3,4,10},{8,9,10},{5,6,7},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,1,5},{2,3,4},{0,1,2},{3,6,7},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,1,4},{2,3,5},{0,1,2},{3,6,7},{4,6,7},{5,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,1,4},{2,3,5},{0,1,2},{3,6,7},{4,6,7},{8,9,10},{8,9,10},{5,6,7},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,1,4},{2,8,9},{0,1,2},{5,6,7},{5,6,7},{8,9,10},{3,4,10},{5,6,7},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,3,5},{1,2,4},{0,1,2},{1,2,7},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{2,3,5},{0,1,4},{0,2,3},{1,6,7},{2,3,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,3,5},{1,2,4},{0,1,4},{2,6,7},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,3,5},{1,2,4},{0,1,5},{2,6,7},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,3,5},{1,2,4},{0,1,2},{4,6,7},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,3,5},{1,2,4},{0,1,2},{6,7,10},{3,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,1,5},{2,3,4},{0,1,2},{3,6,7},{5,6,7},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,1,5},{2,3,4},{0,1,2},{3,6,7},{6,7,10},{4,8,9},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,4,5},{1,2,3},{0,1,2},{3,6,7},{4,6,7},{8,9,10},{5,8,9},{6,7,10},{8,9,10}],by decide +kernel⟩
  · exact ⟨![{0,1,4},{2,3,5},{0,1,2},{3,6,7},{4,6,7},{5,8,9},{8,9,10},{6,7,10},{8,9,10}],by decide +kernel⟩

end FracDenom.PlaneJump
