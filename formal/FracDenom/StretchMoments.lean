/-
For the complete graph, the first two moments of the class
sizes give the whole fractional calculation.
-/
import FracDenom.StretchOrders

open SimpleGraph Finset
namespace FracDenom.Stretch.Clique

variable {V : Type} [Fintype V] [DecidableEq V] {w : Cuts V} {n d k t i : ℕ}

theorem first (w : Cuts V) :
    ∑ x, load w x = ∑ S, S.card*w S := by
  simp only [load,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  simp

theorem inside (S : Finset V) (x : V) :
    (univ.filter (fun y => wrong 1 x y S)).card =
      if x ∈ S then S.card else Fintype.card V - S.card := by
  split <;> rename_i h
  · simp [wrong,h]
  rw [← card_compl]
  congr 1; ext; simp [wrong,h]

theorem coincidences (w : Cuts V) :
    ∑ x, ∑ y, cost w 1 x y =
      ∑ S, (S.card^2 + (Fintype.card V - S.card)^2)*w S := by
  simp only [cost,sum_filter]
  simp_rw [show ∀ x, (∑ y, ∑ S, if wrong 1 x y S then w S else 0) =
    ∑ S, ∑ y, if wrong 1 x y S then w S else 0 from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have e (x : V) : (∑ y, if wrong 1 x y S then w S else 0) =
      (if x ∈ S then S.card else Fintype.card V - S.card)*w S := by
    rw [← sum_filter,sum_const,inside,smul_eq_mul]
  simp_rw [e]
  rw [← sum_mul]
  congr 1
  rw [sum_ite]
  have hs : univ.filter (fun x => x ∉ S) = Sᶜ := by ext; simp
  simp [hs,sq,card_compl]

def energy (w : Cuts V) : ℝ := ∑ x, ∑ y, (cost w 1 x y : ℝ)

def line (n i T k : ℝ) : ℝ := (n^2-2*i*(i+1))*T + (4*i+2-2*n)*n*k

def term (n i x : ℝ) := (n^2-2*i*(i+1)) + (4*i+2-2*n)*x

theorem interpolate (hw : Flat k d w) (i : ℕ) :
    line (Fintype.card V) i (2*k+d) k =
    ∑ S, term (Fintype.card V) i S.card * w S := by
  have h : ∑ S, S.card*w S = Fintype.card V*k := by
    rw [← first];simp [hw.same]
  have hc : (∑ S, (w S:ℝ)) = 2*k+d := by exact_mod_cast hw.size
  have hs : (∑ S, (S.card:ℝ)*w S) = (Fintype.card V:ℝ)*k := by exact_mod_cast h
  simp only [line,term,add_mul _ _ (w _ : ℝ),mul_assoc, sum_add_distrib]
  rw [← Finset.mul_sum,← Finset.mul_sum,hc,hs]

theorem square (w : Cuts V) :
    energy w =
      ∑ S, ((S.card:ℝ)^2 + (Fintype.card V-(S.card:ℝ))^2)*w S := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (coincidences w)
  unfold energy
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (card_le_univ _),Nat.cast_pow] using h

theorem supporting (n : ℝ) (i x : ℕ) :
    term n i x ≤ (x:ℝ)^2 + (n-x)^2 := by
  have h : 0 ≤ ((x:ℝ)-i)*(x-(i+1)) := by
    rcases le_or_gt x i with h|h
    · have he : (x:ℝ) ≤ i := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have he : (i:ℝ)+1 ≤ x := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  unfold term; linarith

theorem lower (hw : Flat k d w) (i : ℕ) :
    line (Fintype.card V) i (2*k+d) k ≤ energy w := by
  rw [square,interpolate hw]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (supporting ..) (Nat.cast_nonneg _)

def Layers (w : Cuts V) (i : ℕ) :=
  ∀ S, w S ≠ 0 → S.card = i ∨ S.card = i+1

theorem Layers.exact (h : Layers w i) (hw : Flat k d w) :
    energy w = line (Fintype.card V) i (2*k+d) k := by
  rw [square,interpolate hw]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : w S = 0
  · simp [hs]
  unfold term
  rcases h _ hs with he | he <;> rw [he] <;> push_cast <;> ring

end FracDenom.Stretch.Clique
