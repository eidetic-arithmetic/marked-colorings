/-
The cell in an arbitrary strictly convex quadrilateral. The four
corners are its ports. Hubs and the two remaining outside vertices
bisect sides, and the spine divides the hub chord into five.
-/
import FracDenom.ThetaSegments

open SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed PlanarDeg4Embed

def mid : Port → Pin := ![6,5,7,4]
def stepPin : Fin 6 → Pin := ![4,8,9,10,11,5]

def Quad (S : Port → Pt) := ∀ i j, j ≠ i → j ≠ i+1 → 0 < crossR (S i) (S (i+1)) (S j)

noncomputable def middle (S : Port → Pt) (i : Port) := segPoint (S i) (S (i+1)) (1/2)

noncomputable def chord (S : Port → Pt) (k : ℕ) :=
  segPoint (middle S 3) (middle S 1) (k/5)

noncomputable def place (S : Port → Pt) : Pin → Pt :=
  ![S 0,S 1,S 2,S 3,middle S 3,middle S 1,middle S 0,middle S 2,
    chord S 1,chord S 2,chord S 3,chord S 4]

variable {S : Port → Pt} {p q : Port} {x : Pin}

theorem at_corner (S : Port → Pt) (i : Port) : place S (pin i) = S i := by fin_cases i <;> rfl

theorem at_mid (S : Port → Pt) (i : Port) : place S (mid i) = middle S i := by fin_cases i <;> rfl

theorem at_step (S : Port → Pt) (i : Fin 6) : place S (stepPin i) = chord S i.val := by
  fin_cases i
  · change middle S 3 = chord S 0
    simp [chord,start]
  · rfl
  · rfl
  · rfl
  · rfl
  · change middle S 1 = chord S 5
    unfold chord
    rw [show (↑(5:ℕ):ℝ)/5 = 1 by norm_num,finish]

theorem cases_pin (i : Pin) : (∃ j, i = pin j) ∨ (∃ j, i = mid j) ∨
    ∃ j : Fin 6, 0 < j.val ∧ j.val < 5 ∧ i = stepPin j := by revert i; decide

theorem disk {c : Pt} {ε : ℝ} (hs : ∀ i, distSq c (S i) ≤ ε^2) (i : Pin) :
    distSq c (place S i) ≤ ε^2 := by
  have hm (i : Port) : distSq c (middle S i) ≤ ε^2 :=
    near_seg (a := S i) (b := S (i+1)) ⟨1/2,by norm_num,by norm_num,rfl⟩ (hs _) (hs _)
  rcases cases_pin i with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,hj,hj',rfl⟩
  · rw [at_corner]; exact hs _
  · rw [at_mid]; exact hm _
  · rw [at_step]
    exact near_seg ⟨j.val/5,by positivity,by have : (j.val : ℝ) < 5 := by exact_mod_cast hj'
                                             linarith,rfl⟩ (hm 3) (hm 1)

namespace Quad
variable (h : Quad S)
include h

theorem distinct (i : Port) : S i ≠ S (i+1) := by
  have hh := h i (i+2) ((show ∀ i : Port, i+2 ≠ i by decide) i)
    ((show ∀ i : Port, i+2 ≠ i+1 by decide) i)
  intro he
  rw [he] at hh
  simp [crossR] at hh

theorem weak (i j : Port) : 0 ≤ crossR (S i) (S (i+1)) (S j) := by
  by_cases he : j = i
  · simp [he,crossR]
  by_cases he' : j = i+1
  · simp [he',crossR,mul_comm]
  exact (h i j he he').le

theorem mid_other (hne : p ≠ q) : 0 < crossR (S p) (S (p+1)) (middle S q) := by
  have he : (q ≠ p ∧ q ≠ p+1) ∨ (q+1 ≠ p ∧ q+1 ≠ p+1) := by
    revert hne; clear h; revert p q; decide
  refine cross_mid (h.weak p q) (h.weak p (q+1)) ?_ (by norm_num) (by norm_num)
  exact he.imp (fun e => h _ _ e.1 e.2) (fun e => h _ _ e.1 e.2)

theorem middles (i j : Port) : 0 ≤ crossR (S i) (S (i+1)) (middle S j) := by
  by_cases he : i = j
  · subst j; rw [middle,crossR_segPoint_self]
  exact (h.mid_other he).le

theorem hubs_ne : middle S 3 ≠ middle S 1 := by
  intro he
  have hh := h.mid_other (show (3:Port) ≠ 1 by decide)
  rw [← he,middle,crossR_segPoint_self] at hh
  exact lt_irrefl _ hh

theorem strict (i : Port) (ha : x ≠ pin i) (hb : x ≠ pin (i+1)) (hm : x ≠ mid i) :
    0 < crossR (S i) (S (i+1)) (place S x) := by
  rcases cases_pin x with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,hj,hj',rfl⟩
  · rw [at_corner]
    exact h i _ (fun e => ha (congrArg pin e)) (fun e => hb (congrArg pin e))
  · rw [at_mid]
    exact h.mid_other (fun e => hm (congrArg mid e.symm))
  · rw [at_step]
    refine cross_mid (h.middles i 3) (h.middles i 1) ?_ (by positivity) ?_
    · rcases eq_or_ne i 3 with rfl|hi
      · exact Or.inr (h.mid_other (by decide))
      · exact Or.inl (h.mid_other hi)
    · have : (j.val:ℝ) < 5 := by exact_mod_cast hj'
      linarith

end Quad

end FracDenom.Theta
