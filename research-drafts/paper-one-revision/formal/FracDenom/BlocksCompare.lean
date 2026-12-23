/-
The weight survives two changed rows, or the union of one row and one column.
-/
import FracDenom.BlocksRepeat

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}

variable {D J : Finset I} (p : Square t d F) (q : Square t d G)

omit [DecidableEq I] in
theorem Square.repeat_row (x : I) {i j : I} (h : i ≠ j) (a : Ω)
    (hi : a ∈ F x i) (hj : a ∈ F x j) : a ∈ p.R x := by
  by_contra he
  exact disjoint_left.mp (p.cdis h) ((mem_union.mp (p.cover x i hi)).resolve_left he)
    ((mem_union.mp (p.cover x j hj)).resolve_left he)

theorem Square.compare (hd : D.card ≤ 2) (hj : J.card ≤ 1)
    (h : ∀ x ∉ D, ∀ i ∉ J, F x i = G x i) : p.r ≤ q.r := by
  have hw := q.room.wide
  have hu := q.bad_total
  have hb := card_union_le D (bad q.R q.r)
  have hf := many_off (X := D ∪ bad q.R q.r) (u := 1) (by omega) rfl
  obtain ⟨x,hx⟩ := card_pos.mp hf
  have ha : x ∉ D := fun he => (mem_sdiff.mp hx).2 (mem_union_left _ he)
  have he : x ∉ bad q.R q.r := fun hh => (mem_sdiff.mp hx).2 (mem_union_right _ hh)
  rw [← normal he]
  apply p.often x J hj
  intro i hi j hj hn a h1 h2
  rw [h x ha i hi] at h1
  rw [h x ha j hj] at h2
  exact q.repeat_row x hn a h1 h2

theorem Square.agree (hd : D.card ≤ 2) (hj : J.card ≤ 1)
    (h : ∀ x ∉ D, ∀ i ∉ J, F x i = G x i) : p.b = q.b := by
  have := p.compare q hd hj h
  have := q.compare p hd hj (fun x hx i hi => (h x hx i hi).symm)
  have := p.split
  have := q.split
  omega

theorem Square.unique (u : Square t d F) : p.b = u.b :=
  p.agree u (D := ∅) (J := ∅) (by simp) (by simp) (fun _ _ _ _ => rfl)

theorem Square.rows_eq (x y : I) (h : ∀ i, i ≠ x → i ≠ y → ∀ j, F i j = G i j) :
    p.b = q.b := by
  have hs : (insert x {y} : Finset I).card ≤ 2 :=
    (card_insert_le x {y}).trans (by simp)
  exact p.agree q hs (J := ∅) (by simp) fun i hi j _ => h i
    (fun e => hi (by simp [e])) (fun e => hi (by simp [e])) j

theorem Square.cols_eq (x y : I) (h : ∀ j, j ≠ x → j ≠ y → ∀ i, F i j = G i j) :
    p.b = q.b := by
  have hr : p.r = q.r := p.turn.rows_eq q.turn x y h
  have := p.split
  have := q.split
  omega

end FracDenom.Blocks
