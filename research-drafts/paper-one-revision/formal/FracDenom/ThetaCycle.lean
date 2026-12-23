/-
A finite certificate for the girth of one block. Each row is a
distance function after removing the indicated edge. It is checked
only for its endpoint gap and for unit change on all other edges.
-/
import FracDenom.ThetaGraph
import FracDenom.Distant

open SimpleGraph
namespace FracDenom.Theta

theorem distance_bound {V : Type} {G : SimpleGraph V} {x y a b : V} {D : V → ℕ}
    (h : ∀ i j, G.Adj i j → s(x,y) ≠ s(i,j) → D j ≤ D i + 1) (w : G.Walk a b)
    (hw : s(x,y) ∉ w.edges) : D b ≤ D a + w.length := by
  induction w with
  | nil => simp
  | @cons u v z e w ih =>
    rw [Walk.edges_cons,List.mem_cons,not_or] at hw
    have := h u v e hw.1
    have := ih hw.2
    rw [Walk.length_cons]
    omega

def table : List ((Pin × Pin) × (Pin → ℕ)) :=
  [((4,0),![7,5,3,1,0,4,6,2,1,2,3,4]),
   ((0,6),![0,6,4,2,1,5,7,3,2,3,4,5]),
   ((6,1),![1,7,5,3,2,6,0,4,3,4,5,6]),
   ((1,5),![2,0,6,4,3,7,1,5,4,5,6,7]),
   ((4,3),![1,3,5,7,0,4,2,6,1,2,3,4]),
   ((3,7),![2,4,6,0,1,5,3,7,2,3,4,5]),
   ((7,2),![3,5,7,1,2,6,4,0,3,4,5,6]),
   ((2,5),![4,6,0,2,3,7,5,1,4,5,6,7]),
   ((4,8),![1,3,3,1,0,4,2,2,8,7,6,5]),
   ((8,9),![2,4,4,2,1,5,3,3,0,8,7,6]),
   ((9,10),![3,5,5,3,2,6,4,4,1,0,8,7]),
   ((10,11),![4,6,6,4,3,7,5,5,2,1,0,8]),
   ((11,5),![5,7,7,5,4,8,6,6,3,2,1,0])]

theorem rows : table.map Prod.fst = ed := by rfl

set_option maxRecDepth 4000 in
theorem checked : ∀ r ∈ table, r.2 r.1.1 + 7 ≤ r.2 r.1.2 ∧
    ∀ e ∈ ed, e ≠ r.1 → r.2 e.2 ≤ r.2 e.1 + 1 ∧ r.2 e.1 ≤ r.2 e.2 + 1 := by
  decide

theorem detour {x y : Pin} (e : (x,y) ∈ ed) (w : block.Walk x y) (hw : s(x,y) ∉ w.edges) :
    7 ≤ w.length := by
  rw [← rows] at e
  obtain ⟨⟨⟨a,b⟩,D⟩,hr,he⟩ := List.mem_map.mp e
  change (a,b) = (x,y) at he
  cases he
  obtain ⟨hh,ha⟩ := checked _ hr
  change D x + 7 ≤ D y at hh
  have h (i j : Pin) (e : block.Adj i j) (hn : s(x,y) ≠ s(i,j)) : D j ≤ D i + 1 := by
    rcases e with h|h
    · exact (ha (i,j) h (fun he => hn (by cases (show (i,j) = (x,y) from he); rfl))).1
    · exact (ha (j,i) h (fun he => hn (by cases (show (j,i) = (x,y) from he); rw [Sym2.eq_swap]))).2
  have := distance_bound h w hw
  omega

theorem block_girth : 8 ≤ block.egirth := by
  apply le_egirth.mpr
  intro x w hw
  cases w with
  | nil => exact (hw.ne_nil rfl).elim
  | @cons _ y _ e w =>
    have hn := ((Walk.isTrail_cons ..).mp hw.isTrail).2
    have h : 7 ≤ w.length := by
      rcases e with e|e
      · have h := detour e w.reverse (by simpa using hn)
        simpa using h
      · exact detour e w (by rw [Sym2.eq_swap]; exact hn)
    rw [Walk.length_cons]
    exact_mod_cast Nat.succ_le_succ h

end FracDenom.Theta
