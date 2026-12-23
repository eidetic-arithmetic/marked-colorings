/-
Two-name descent on all subsets at once. The two subset sizes need not agree.
-/
import FracDenom.DescentRule

open Finset SimpleGraph
namespace FracDenom.Controller


open Descent
variable {n a b : ℕ} {A B C D : Finset (Fin n)}

theorem kept (r : Adjust a A B) (s : Adjust b C D)
    (h : Disjoint A C) (e : a+b ≤ A.card+C.card) {x : Fin n} (u : x ∈ B) (v : x ∈ D) :
    x ∈ A := by
  by_contra hn
  obtain ⟨ha,hm⟩ := r.insert x u hn
  obtain ⟨y,hy,ly⟩ := s.remove (by omega) x v
  exact ly.not_ge (hm y (fun t => disjoint_left.mp h t hy))

theorem simultaneous (n : ℕ) :
    ∃ H : Finset (Names n) → Finset (Fin n),
      (∀ A, (H A).card = min n (A.card-1)) ∧
      ∀ A B, Disjoint A B → Disjoint (H A) (H B) := by
  let m := fun A : Finset (Names n) => min n (A.card-1)
  have ha (A : Finset (Names n)) : ∃ B, Adjust (m A) (old A) B := by
    have h := Descent.split A
    have u : (old A).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    have v : (pair A).card ≤ 2 := (card_le_univ _).trans_eq Fintype.card_bool
    unfold m
    exact adjust (min_le_left ..) (by omega) (by omega)
  choose H q using ha
  refine ⟨H,fun A => (q A).size,fun A B hd => ?_⟩
  obtain ⟨h,g⟩ := safe hd
  have e := (card_union_of_disjoint g).symm.trans_le
    ((card_le_univ _).trans_eq Fintype.card_bool)
  by_cases u : A.card = 0
  · have hA := (q A).size
    rw [card_eq_zero.mp (hA.trans (by simp [m,u]))]
    simp
  by_cases v : B.card = 0
  · have hB := (q B).size
    rw [card_eq_zero.mp (hB.trans (by simp [m,v]))]
    simp
  have k : m A + m B ≤ (old A).card+(old B).card := by
    have := Descent.split A
    have := Descent.split B
    unfold m
    omega
  refine disjoint_left.mpr fun _ x y => ?_
  exact disjoint_left.mp h
    (kept (q A) (q B) h k x y)
    (kept (q B) (q A) h.symm (by omega) y x)

end FracDenom.Controller
