/-
Translate comparisons on a bounded set of bits. A long disjunction
of individual bits is allowed at linear cost.
-/
import FracDenom.BranchLocal

open Finset
namespace FracDenom.Branch

variable {W I : Type} {d e s : ℕ} {p q : Test W}

def budget (d : ℕ) := 3*(2^d + 2^d)+1

theorem terms [Fintype I] (T : I → Term W) (h : ∀ i, (T i).card ≤ d) :
    Compiles d (3*Fintype.card I+1) (fun s σ => s ≤ ∑ i, tally σ (hit (T i))) := by
  let a := (Fintype.equivFin I).symm
  let L : Row W := ⟨_,fun j => T (a j)⟩
  refine (Compiles.row L (d := d) (fun j => h _)).iff ?_
  intro s σ
  change (s ≤ ∑ j, tally σ (hit (T (a j)))) ↔ _
  rw [Equiv.sum_comp a (fun i => tally σ (hit (T i)))]

theorem Local.every (h : Local d p) :
    Compiles d (budget d) (fun _ σ => ∀ i, p (σ i)) := by
  obtain ⟨E⟩ := h.expand
  have he := (terms E.term E.small).weaken le_rfl (show 3*Fintype.card E.I+1 ≤ budget d by
    have := E.bound; unfold budget; omega)
  refine he.iff ?_
  intro s σ
  rw [E.compute,tally_all]

theorem Local.ge (hp : Local d p) (hq : Local d q) :
    Compiles d (budget d) (fun _ σ => tally σ q ≤ tally σ p) := by
  obtain ⟨E⟩ := hp.expand
  obtain ⟨F⟩ := hq.not.expand
  let T : E.I ⊕ F.I → Term W := Sum.elim E.term F.term
  have hs : ∀ i, (T i).card ≤ d := by
    rintro (i|i)
    · exact E.small _
    · exact F.small _
  have hc : 3*Fintype.card (E.I ⊕ F.I)+1 ≤ budget d := by
    have := E.bound
    have := F.bound
    rw [Fintype.card_sum]
    unfold budget
    omega
  refine ((terms T hs).weaken le_rfl hc).iff ?_
  intro s σ
  simp only [T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,E.compute,F.compute]
  have := tally_not σ q
  omega

theorem Local.equal (hp : Local d p) (hq : Local d q) :
    Compiles d (2*budget d) (fun _ σ => tally σ p = tally σ q) := by
  rw [two_mul]
  exact ((hq.ge hp).both (hp.ge hq)).iff fun _ _ => le_antisymm_iff.symm

theorem some_bit [Fintype I] (v : I → W) (hd : 1 ≤ d) :
    Compiles d (3*Fintype.card I+1)
      (fun s σ => s ≤ ∑ i, tally σ (fun a => a (v i) = true)) := by
  let T : I → Term W := fun i => {(v i,true)}
  refine (terms T (d := d) (fun i => (card_singleton _).le.trans hd)).iff ?_
  intro s σ
  have e (i) : hit (T i) = fun a => a (v i) = true := by ext; simp [hit,T]
  simp only [e]

end FracDenom.Branch
