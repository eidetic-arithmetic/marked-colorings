/-
Three copies suffice. The edges meeting left ports at both ends
form a graph of maximum degree two. Give each vertex a common
left label, then choose the right labels one edge at a time.
-/
import FracDenom.ThetaGraph

open SimpleGraph Finset
namespace FracDenom.Theta

abbrev Label := Fin 3

def label (a : Label) (i : Bool) (b : Label) (j z : Bool) : Label :=
  if i then
    if j && a != b then b
    else if i && j && z then a+2
    else if a+1 = b then a+2 else a+1
  else a

theorem local_label : ∀ a i b j z, (label a i b j z = a ↔ i = false) := by decide

theorem edge_label : ∀ a i b j z, (i = false → j = false → a ≠ b) →
    label a i b j z ≠ label b j a i (!z) := by decide

variable {V : Type} {G : SimpleGraph V} {t : Slots V}

def leftGraph (G : SimpleGraph V) (t : Slots V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ side (t x y) = false ∧ side (t y x) = false
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

structure Labels (G : SimpleGraph V) (t : Slots V) (L : V → Port → Label) : Prop where
  across : ∀ x y, G.Adj x y → L x (t x y) ≠ L y (t y x)
  sides : ∀ x p q, side p ≠ side q → L x p ≠ L x q

variable [Fintype V]

theorem left_deg (h : Assigned G t) : DegLE (leftGraph G t) 2 := by
  classical
  intro x
  rw [← Girth.card_nbr]
  have hu : ({0,3} : Finset Port).card = 2 := by decide
  refine (card_le_card_of_injOn (t x) ?_ ?_).trans_eq hu
  · intro u e
    have ha : side (t x u) = false := (Girth.mem_nbr.mp e).2.1
    exact (show ∀ p : Port, side p = false → p ∈ ({0,3} : Finset Port) by decide) _ ha
  · intro u a v b
    exact h x u v (Girth.mem_nbr.mp a).1 (Girth.mem_nbr.mp b).1

theorem labels (h : Assigned G t) : ∃ L, Labels G t L := by
  classical
  obtain ⟨C⟩ := Girth.color (left_deg h) (show 2 < 3 by decide)
  let r := Fintype.equivFin V
  let E := fun x y => label (C x) (side (t x y)) (C y) (side (t y x)) (decide (r x < r y))
  have hd (x y : V) (e : G.Adj x y) : E x y ≠ E y x := by
    have hz : decide (r y < r x) = !decide (r x < r y) := by
      rcases lt_or_gt_of_ne (r.injective.ne e.ne) with a|a
      · simp [a,not_lt.mpr a.le]
      · simp [a,not_lt.mpr a.le]
    unfold E
    rw [hz]
    exact edge_label _ _ _ _ _ fun a b => C.valid ⟨e,a,b⟩
  have choose_one (x : V) (p : Port) : ∃ l : Label, (l = C x ↔ side p = false) ∧
      ∀ y, G.Adj x y → t x y = p → l = E x y := by
    by_cases he : ∃ y, G.Adj x y ∧ t x y = p
    · obtain ⟨y,e,rfl⟩ := he
      exact ⟨E x y,local_label _ _ _ _ _,fun u a b => by rw [h x u y a e b]⟩
    · exact ⟨label (C x) (side p) 0 false false,local_label _ _ _ _ _,
        fun y a b => (he ⟨y,a,b⟩).elim⟩
  choose L hl he using choose_one
  refine ⟨L,fun x y e => ?_,fun x p q hpq h' => hpq ?_⟩
  · rw [he x _ y e rfl,he y _ x e.symm rfl]
    exact hd x y e
  · have a := hl x p
    have b := hl x q
    rw [h'] at a
    exact Bool.eq_iff_iff.mpr (by cases hi : side p <;> cases hj : side q <;> simp_all)

end FracDenom.Theta
