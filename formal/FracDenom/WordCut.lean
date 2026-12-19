/-
Extract a specified number of identical letters and combine a solution
for them with a solution of the residual problem, for either reading.
-/
import FracDenom.Worst

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I : Type} {G : SimpleGraph V} {a : V} {b : I → V}
    {d s m n : ℕ} {w : Fin (d+s) → I → Bool}

lemma WordOccurs.glue (e : Fin d ⊕ Fin s ≃ Fin (d+s))
    (hl : WordOccurs G a b (fun j => w (e (.inl j))) m)
    (hr : WordOccurs G a b (fun j => w (e (.inr j))) n) :
    WordOccurs G a b w (m+n) := by
  obtain ⟨A,j,k,f,hA,l,hil,hal,hbl⟩ := hl
  obtain ⟨B,j',k',g,hB,r,hir,har,hbr⟩ := hr
  refine ⟨_,inferInstance,inferInstance,f.sum g,by simp [hA,hB],
    Sum.map l r ∘ e.symm,(Sum.map_injective.mpr ⟨hil,hir⟩).comp e.symm.injective,?_,?_⟩
  · intro i
    obtain ⟨p,rfl⟩ := e.surjective i
    cases p <;> simp [Fold.sum,hal,har]
  · intro i z
    obtain ⟨p,rfl⟩ := e.surjective i
    cases p <;> simp [Fold.sum,hbl,hbr]

namespace Direct

lemma freq_cut (e : Fin d ⊕ Fin s ≃ Fin (d+s)) :
    freq w = freq (fun j => w (e (.inl j))) + freq (fun j => w (e (.inr j))) := by
  funext i
  simp only [Pi.add_apply,freq,Finset.card_filter]
  rw [← Equiv.sum_comp e (fun j => if w j i then 1 else (0:ℕ)),Fintype.sum_sum_type]

end Direct

namespace Reading
variable (r : Reading)

lemma glue (e : Fin d ⊕ Fin s ≃ Fin (d+s))
    (hl : r.Fits G a b (fun j => w (e (.inl j))) m)
    (hr : r.Fits G a b (fun j => w (e (.inr j))) n) :
    r.Fits G a b w (m+n) := by
  cases r
  · change Occurs G a b (d+s) (m+n) (Direct.freq w)
    rw [Direct.freq_cut e]
    exact Occurs.add hl hr
  · exact WordOccurs.glue e hl hr

variable [Fintype I] [DecidableEq I]

lemma cut {u : I → Bool} (hu : d ≤ (univ.filter fun j => w j = u).card) :
    ∃ e : Fin d ⊕ Fin s ≃ Fin (d+s), ∀ j, w (e (.inl j)) = u := by
  obtain ⟨S,hs,hS⟩ := Finset.exists_subset_card_eq hu
  let p := fun i => i ∈ S
  let l : Fin d ≃ {i // p i} :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  have ht : Fintype.card {i // ¬p i} = s := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {i // p i} = d := (Fintype.card_coe S).trans hS
    omega
  let t := (Fintype.equivFinOfCardEq ht).symm
  exact ⟨(Equiv.sumCongr l t).trans (Equiv.sumCompl p),
    fun j => (mem_filter.mp (hs (l j).2)).2⟩

variable [Fintype V] [DecidableEq V]

lemma replace (h : FreeMarks G a b) {u : I → Bool}
    (hu : d ≤ (univ.filter fun j => w j = u).card)
    (ht : HasFold (Corner.graph G a b u) d m) :
    r.cost G a b w ≤ m + r.worst G a b s := by
  obtain ⟨e,he⟩ := cut hu
  let z := fun j => w (e (.inr j))
  have hl : r.Fits G a b (fun j => w (e (.inl j))) m := by
    simp_rw [he]; exact (r.constant u).mpr ((Corner.occurs_iff h u d m).mpr ht)
  exact (r.cost_le (r.glue e hl (r.realizes h z))).trans
    (Nat.add_le_add_left (r.cost_le_worst G a b z) m)

end Reading
end FracDenom
