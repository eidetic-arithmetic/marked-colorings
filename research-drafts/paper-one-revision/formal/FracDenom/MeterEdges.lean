/-
All edges of the table graph are allowed. The common anchor,
false wire and constant number of pin selectors use the last level.
-/
import FracDenom.MeterLevel

open SimpleGraph
set_option synthInstance.maxSize 10000
namespace FracDenom.Meter
open SectorProg Sectors

variable {h u v : ℕ} {x y : Node h u v}

lemma related (e : x.1 = y.1 ∨ (Direct.system (sys (prog h u v))).conflict x y) :
    Close (stage x) (stage y) := by
  rcases e with e | (g | g)
  · unfold stage; rw [e]; exact same _
  · rcases g with ⟨w,a,r,rfl,rfl⟩ | ⟨w,r,rfl,rfl⟩ | ⟨c,i,j,_,rfl,rfl⟩ |
      ⟨c,j,rfl,rfl⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · exact Or.inl rfl
    · rcases w with w|w
      · exact same (wire w)
      · exact w.elim
    · exact together c i j
    · exact selector c j
    · exact e.elim
    · exact e.elim
  · obtain ⟨w,a,rfl,rfl⟩ := g
    change Close (wire w) (wire (Direct.rep (sys (prog h u v)) w))
    rw [rep]; exact same _

theorem adjacent (e : (core h u v).Adj x y) :
    (stage x).val ≤ (stage y).val+1 ∨ (stage x).val = h+1 := by
  have he : Close (stage x) (stage y) := by
    rcases (fromRel_adj ..).mp e with ⟨-,d|d⟩
    · exact related d
    · exact (related d).symm
  unfold Close at he
  omega

end FracDenom.Meter
