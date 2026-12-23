/-
The reduced path between two origins. A surviving first edge identifies a branch.
-/
import FracDenom.MedianWords

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}

omit [DecidableEq Ω] in
theorem last_cons (x : Ω) {p : List Ω} (hp : p ≠ []) :
    (x::p).getLast? = p.getLast? := by cases p <;> simp_all

theorem unopposed (h : Clean (x::p)) (he : q.head? ≠ some x) :
    (follow (x::p) q).head? = (x::p).getLast? := by
  induction p generalizing x q with
  | nil => rw [follow,move_fresh he,follow]; rfl
  | cons y p ih =>
    have hs : y ≠ x := by
      intro e
      exact (show _ ∧ _ from h).1 (by rw [e]; rfl)
    rw [follow,move_fresh he,last_cons x (by simp)]
    exact ih (show _ ∧ _ from h).2 (by simpa using hs.symm)

theorem left_branch (h : Clean p) (q : List Ω) :
    (follow p q).head? = p.getLast? ∨ q = p ++ follow p q := by
  induction p generalizing q with
  | nil => exact Or.inr rfl
  | cons x p ih =>
    by_cases he : q.head? = some x
    · obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp he
      rw [follow,move_same]
      rcases ih (show _ ∧ _ from h).2 q with hu|hu
      · by_cases hp : p = []
        · subst p; exact Or.inr rfl
        exact Or.inl (hu.trans (last_cons x hp).symm)
      exact Or.inr (congrArg (List.cons x) hu)
    exact Or.inl (unopposed h he)

theorem follows_nil (h : Clean p) (q : List Ω) : follow p q = [] ↔ p = q := by
  constructor
  · intro he
    rcases left_branch h q with hv|hv
    · rw [he,List.head?_nil] at hv
      have hp := List.getLast?_eq_none_iff.mp hv.symm
      subst p; exact he.symm
    rw [hv,he,List.append_nil]
  rintro rfl
  clear h
  induction p with
  | nil => rfl
  | cons x p ih => rw [follow,move_same,ih]

theorem missed_branch (h : Clean p) (q : List Ω)
    (he : (follow p (move x q)).head? = some y) (ha : p.getLast? ≠ some y) :
    p.length ≤ q.length ∧
      (p.length = q.length → p ≠ [] → p.head? = some x ∧ q.head? ≠ some x) := by
  have hc := (left_branch h (move x q)).resolve_left (fun e => ha (e.symm.trans he))
  obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp he
  rw [hr] at hc
  have hl := congrArg List.length hc
  simp only [List.length_append,List.length_cons] at hl
  have := move_bounds x q
  refine ⟨by omega,fun hu hp => ?_⟩
  obtain ⟨h1,h2⟩ := move_grow (x := x) (p := q) (by omega)
  refine ⟨?_,h1⟩
  rw [h2] at hc
  cases p with
  | nil => contradiction
  | cons b p => exact congrArg some (List.cons.inj hc).1.symm

theorem avoiding_both (h : Clean p) (g : Clean q) (u : Ω)
    (hp : (follow p (move u q)).head? = some x) (hq : (follow q (move u p)).head? = some y)
    (ha : p.getLast? ≠ some x) (hb : q.getLast? ≠ some y) : p = [] ∧ q = [] := by
  obtain ⟨ht,he⟩ := missed_branch h q hp ha
  obtain ⟨ht',he'⟩ := missed_branch g p hq hb
  have hs : p = [] := by
    by_contra hn
    have := he (by omega) hn
    have h' := he' (by omega) (List.length_pos_iff.mp (show 0 < q.length by
      have := List.length_pos_iff.mpr hn; omega))
    exact this.2 h'.1
  subst p
  exact ⟨rfl,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht')⟩

end FracDenom.Median
