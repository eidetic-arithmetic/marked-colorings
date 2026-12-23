/-
Sum an arbitrary family of local counts in one row, by expanding
each event separately. Repetitions count with multiplicity.
-/
import FracDenom.BranchCompare

open Finset
namespace FracDenom.Branch

variable {W I : Type} {d : ℕ} {p q r t : Test W}

def sumCost (d n : ℕ) := 3*(n*2^d)+1

theorem local_sum [Fintype I] (p : I → Test W) (h : ∀ i, Local d (p i)) :
    Compiles d (sumCost d (Fintype.card I)) (fun s σ => s ≤ ∑ i, tally σ (p i)) := by
  classical
  let E i := Classical.choice (h i).expand
  let J := Σ i, (E i).I
  have hc : Fintype.card J ≤ Fintype.card I * 2^d := by
    simp only [J,Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) fun i _ => (E i).bound
  have he := terms (fun v : J => (E v.1).term v.2) (fun v => (E v.1).small v.2)
  refine (he.weaken le_rfl (by unfold sumCost; omega)).iff ?_
  intro s σ
  simp only [J,Fintype.sum_sigma,Expansion.compute]

theorem Local.le_pair (hp : Local d p) (hq : Local d q) (hr : Local d r) :
    Compiles d (sumCost d 3) (fun _ σ => tally σ p ≤ tally σ q + tally σ r) := by
  let T : Fin 3 → Test W := ![fun a => ¬ p a,q,r]
  have ht (i) : Local d (T i) := by
    fin_cases i
    · exact hp.not
    · exact hq
    · exact hr
  have h := local_sum T ht
  rw [Fintype.card_fin] at h
  refine h.iff ?_
  intro s σ
  simp only [Fin.sum_univ_three,show T 0 = (fun a => ¬ p a) from rfl,
    show T 1 = q from rfl,show T 2 = r from rfl]
  have := tally_not σ p
  omega

theorem Local.le_triple (hp : Local d p) (hq : Local d q) (hr : Local d r) (ht : Local d t) :
    Compiles d (sumCost d 4) (fun _ σ => tally σ p ≤ tally σ q + tally σ r + tally σ t) := by
  let T : Fin 4 → Test W := ![fun a => ¬ p a,q,r,t]
  have hl (i) : Local d (T i) := by
    fin_cases i
    · exact hp.not
    · exact hq
    · exact hr
    · exact ht
  have h := local_sum T hl
  rw [Fintype.card_fin] at h
  refine h.iff ?_
  intro s σ
  simp only [Fin.sum_univ_four,show T 0 = (fun a => ¬ p a) from rfl,
    show T 1 = q from rfl,show T 2 = r from rfl,show T 3 = t from rfl]
  have := tally_not σ p
  omega

end FracDenom.Branch
