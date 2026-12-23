/-
Require exactly one of many bits at each position. Compare one
total with s, and exclude simultaneous selections in pairs.
-/
import FracDenom.BranchCompare

open Finset
namespace FracDenom.Branch

variable {W I : Type} [Fintype I] {d s : ℕ}

theorem by_position (v : I → W) (σ : Fin s → W → Bool) :
    (∑ i, tally σ (fun a => a (v i) = true)) =
      ∑ x, (univ.filter (fun i => σ x (v i) = true)).card := by
  classical
  simp_rw [tally_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let A := univ.filter (fun i => σ x (v i) = true)
  have he : (A.card : ℕ) = ∑ _i ∈ A, 1 := by simp
  rw [he]
  unfold A
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : σ x (v i) = true <;> simp [h]

def oneCost (d m : ℕ) := 3*m+1+m*(m*budget d)

theorem exactly_one (v : I → W) (hd : 2 ≤ d) :
    Compiles d (oneCost d (Fintype.card I)) (fun _ σ => ∀ x, ∃! i, σ x (v i) = true) := by
  classical
  let P (i j : I) : Test W := fun a => a (v i) = true → a (v j) = true → i = j
  have loc (i j : I) : Local d (P i j) := by
    exact ((variable_bit (v i) true).pair (F := fun p q => p → q → i = j)
      (variable_bit (v j) true)).small hd
  have ex : Compiles d (Fintype.card I*(Fintype.card I*budget d))
      (fun _ σ => ∀ i j x, P i j (σ x)) :=
    Compiles.group (Q := fun i _ σ => ∀ j x, P i j (σ x))
      (fun i => Compiles.group (Q := fun j _ σ => ∀ x, P i j (σ x)) fun j => (loc i j).every)
  refine ((some_bit v (d := d) (by omega)).both ex).iff ?_
  intro s σ
  let A (x) := univ.filter (fun i => σ x (v i) = true)
  have hA (x i) : i ∈ A x ↔ σ x (v i) = true := by simp [A]
  change (s ≤ ∑ i, tally σ (fun a => a (v i) = true)) ∧
      (∀ i j x, P i j (σ x)) ↔ ∀ x, ∃! i, σ x (v i) = true
  rw [by_position]
  constructor
  · rintro ⟨hl,hp⟩
    have hu (x) : (A x).card ≤ 1 :=
      card_le_one.mpr (fun i hi j hj => hp i j x ((hA ..).mp hi) ((hA ..).mp hj))
    have he := (sum_le_sum (s := univ) fun x _ => hu x).antisymm
      (show ∑ _x : Fin s, 1 ≤ ∑ x, (A x).card by simpa only [sum_const,card_univ,
        Fintype.card_fin,smul_eq_mul,mul_one] using hl)
    intro x
    have hx : (A x).card = 1 := (sum_eq_sum_iff_of_le (fun y _ => hu y)).mp he x (mem_univ _)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A x).card by omega)
    exact ⟨i,(hA _ _).mp hi,fun j hj => hp j i x hj ((hA _ _).mp hi)⟩
  · intro h
    constructor
    · have hl (x) : 1 ≤ (A x).card := by
        obtain ⟨i,hi,_⟩ := h x
        exact card_pos.mpr ⟨i,(hA ..).mpr hi⟩
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
        using (sum_le_sum (s := univ) fun x _ => hl x)
    · exact fun _ _ x hi hj => (h x).unique hi hj

end FracDenom.Branch
