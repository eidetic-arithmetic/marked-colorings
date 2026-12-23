/-
Replacing a single site of a frame by an exceptional vertex preserves every edge.
-/
import FracDenom.OrbitRecords

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}


noncomputable def setting (p : Band) (D : I → ℕ) (k : I) : Series p D :=
  fun l => if l = k then loseFrame p (D l) else gainFrame p (D l)

theorem setting_legal (p : Band) (D : I → ℕ) (k : I) : Legal (setting p D k) := by
  intro l
  unfold setting
  split_ifs
  · exact proper_panel p.rank 1 _
  exact proper_panel p.rank 1 _

theorem setting_short (D : I → ℕ) (k : I) (i : Site p) :
    0 ∈ (row (setting p D k) i k).val ↔ i ∈ arc (p.h-1) 0 := by
  rw [row,setting,ite_eq_left rfl,lose_short]

theorem inserted_adj (w : ExceptionAt D E) (e : Neighbors (0:Site p) i) {X : Tuples p D}
    (hk : Disjoint (lose p (D w.val)) (X w.val).val)
    (hl : ∀ l, l ≠ w.val → X l = gainFrame p (D l) i) :
    (trial p D E).Adj (.inr w) (enter E (basepoint p i) X) := by
  refine ⟨by simp [enter],.inr rfl,fun l => ?_,fun s hs => ?_⟩
  · rw [largeAt_enter,largeAt]
    split_ifs with he
    · rw [he]; exact hk
    rw [hl l he]
    exact gain_disjoint _ e
  rw [smallAt_enter E _ _ hs,smallAt]
  have hh := basepoint_maps p e
  rw [basepoint_zero] at hh
  exact proper_extraOffer hs hh

theorem inserted_neighbor (p : Band) (w : ExceptionAt D E) :
    ∃ x : Color p, ∃ X : Tuples p D, (trial p D E).Adj (.inr w) (enter E x X) ∧
      0 ∈ (X w.val).val := by
  have e := edges (0:Site p)
  obtain ⟨Y,hy,hd⟩ := lose_free p (D w.val)
  let X := Function.update (row (setting p D w.val) (0+p.h)) w.val Y
  refine ⟨_,X,inserted_adj w e ?_ ?_,?_⟩
  · simpa [X]
  · intro l he
    simp [X,he,row,setting]
  simpa [X]

noncomputable def inserted (p : Band) (w : ExceptionAt D E) (i : Site p) : Entry p D E :=
  if i = 0 then .inr w else enter E (basepoint p i) (row (setting p D w.val) i)

theorem inserted_zero (p : Band) (w : ExceptionAt D E) : inserted p w 0 = .inr w := by
  simp [inserted]

theorem inserted_edge (w : ExceptionAt D E) (e : Neighbors (0:Site p) i) :
    (trial p D E).Adj (.inr w) (inserted p w i) := by
  rw [inserted,ite_eq_right e.ne.symm]
  refine inserted_adj w e ?_ (fun l he => by simp [row,setting,he])
  simpa [row,setting] using lose_disjoint (D w.val) e

theorem inserted_hom [Nonempty I] (w : ExceptionAt D E) (e : Neighbors i j) :
    (trial p D E).Adj (inserted p w i) (inserted p w j) := by
  by_cases hi : i = 0
  · subst i
    rw [inserted_zero]
    exact inserted_edge w e
  by_cases hj : j = 0
  · subst j
    rw [inserted_zero]
    exact (inserted_edge w e.symm).symm
  rw [inserted,ite_eq_right hi,inserted,ite_eq_right hj]
  have hh := basepoint_maps p e
  exact enter_hom E (X := (basepoint p i,row (setting p D w.val) i))
    (Y := (basepoint p j,row (setting p D w.val) j))
    ⟨hh.ne,hh,fun _ => setting_legal _ _ _ _ e⟩

end FracDenom.Orbit
