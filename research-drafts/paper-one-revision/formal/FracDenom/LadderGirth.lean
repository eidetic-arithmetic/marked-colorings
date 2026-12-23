/-
An external edge requires a detour of length at least 6D+2.
All shorter cycles stay inside the individual ladders.
-/
import FracDenom.LadderHeight

open SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned Port)

variable {D : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V} {t : Slots V} {a b : V}

omit [Fintype V] in
theorem edge_form {x y : Site D V} (e : (net D G t).Adj x y) :
    (x.1 = y.1 ∧ (block D).Adj x.2 y.2) ∨
      (∃ a b, G.Adj a b ∧ x = point D t a b ∧ y = point D t b a) := by
  rcases e with h|⟨e,he,hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨_,_,e,Prod.ext rfl he,Prod.ext rfl hf⟩

theorem level_step (ht : Assigned G t) (a b : V) (x y : Site D V) (h : (net D G t).Adj x y)
    (hn : s(point D t a b,point D t b a) ≠ s(x,y)) :
    level G t a b y ≤ level G t a b x+1 := by
  rcases edge_form h with ⟨e,f⟩|⟨u,v,e,rfl,rfl⟩
  · exact level_row G t a b e f
  rw [level_point ht D a b e,level_point ht D a b e.symm]
  apply facing
  rintro ⟨rfl,rfl⟩
  exact hn rfl

theorem outside_detour (ht : Assigned G t) {x y : Site D V} (e : (net D G t).Adj x y)
    (h : ¬ (Distant.pieces V (block D)).Adj x y)
    (w : (net D G t).Walk x y) (hw : s(x,y) ∉ w.edges) : 6*D+2 ≤ w.length := by
  obtain ⟨a,b,hab,rfl,rfl⟩ := (edge_form e).resolve_left h
  have hh := Theta.distance_bound (level_step ht a b) w hw
  rw [level_point ht D a b hab,level_point ht D a b hab.symm] at hh
  simpa [value,hab.ne.symm] using hh

theorem girth (hd : 0 < D) (ht : Assigned G t) : ((4*D+4:ℕ) : ℕ∞) ≤ (net D G t).egirth := by
  apply protect (g := 4*D+3) (Distant.pieces_wide V (block_girth hd))
  intro x y e h w hw
  exact (show 4*D+3 ≤ 6*D+2 by omega).trans (outside_detour ht e h w hw)

theorem short_cycle (ht : Assigned G t) {z : Site D V} {w : (net D G t).Walk z z}
    (hw : w.IsCycle) (hl : w.length < 6*D+3) :
    ∀ e ∈ w.edges, e ∈ (Distant.pieces V (block D)).edgeSet :=
  restrict hw (g := 6*D+2) (by omega) (outside_detour ht)

end FracDenom.Ladder
