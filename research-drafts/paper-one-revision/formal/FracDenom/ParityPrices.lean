/-
All proper subsets have one prescribed set of tight folds.
Only the full matching uses the second set. A shared positive
fold fixes the fractional value throughout.
-/
import FracDenom.ParityAnswers

open SimpleGraph Finset
namespace FracDenom.Parity
open Diagram

variable {V : Type} [Fintype V] [DecidableEq V] {j s n d q D g : ℕ} {G : SimpleGraph V}
    {e : Fin j → V × V} {S T : AddSubmonoid ℕ} {A : Finset (Fin j)}

def live (S T : AddSubmonoid ℕ) (A : Finset (Fin j)) (s : ℕ) :=
  s ∈ S ∧ (A = univ → s ∈ T)

namespace Installed

variable (h : Installed S T D g G e)
include h

theorem settings (A : Finset (Fin j)) :
    (Diagram.select G e A).Connected ∧
    DegLE (Diagram.select G e A) D ∧ g ≤ (Diagram.select G e A).egirth := by
  have hx := select_mono G e (subset_univ A)
  exact ⟨h.linked.mono le_sup_left,DegLE.mono hx h.degree,h.wide.trans (egirth_anti hx)⟩

theorem tight : HasFold (Diagram.select G e A) s (3*s) ↔ live S T A s := by
  rw [has_iff e]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨_,_,hc,he⟩ := h.answers.mp hz
    refine ⟨(he rfl).2.1,fun ha => ?_⟩
    have hw : z = 0 := funext fun i => hc i (by simp [ha])
    exact zero_table (hw ▸ he rfl)
  · rintro ⟨hs,ht⟩
    by_cases ha : A = univ
    · exact ⟨0,h.answers.mpr ⟨le_rfl,fun _ => Nat.zero_le _,zero_closed,
        fun _ => ⟨fun _ => Nat.zero_le _,hs,Or.inl (ht ha)⟩⟩⟩
    obtain ⟨k,hk⟩ : ∃ k, k ∉ A := by
      by_contra! hh
      exact ha (eq_univ_of_forall hh)
    obtain ⟨w,hw,_⟩ := (h.project hk (fun _ => Nat.zero_le s) (zero_closed (A := A))).mpr
      ⟨le_rfl,fun _ => hs⟩
    exact ⟨w,hw⟩

theorem prices (A : Finset (Fin j)) (s : ℕ) [Decidable (live S T A s)] :
    foldPrice (Diagram.select G e A) s = if live S T A s then 3*s else 3*s+1 := by
  have hl : 3*s ≤ foldPrice (Diagram.select G e A) s := by
    obtain ⟨_,he⟩ := (has_iff e).mp (foldPrice.has (Diagram.select G e A) s)
    exact (h.answers.mp he).1
  split
  · exact (h.tight.mpr ‹_›).bound.antisymm hl
  · have hh : HasFold (Diagram.select G e A) s (3*s+1) :=
      (has_iff e).mpr ⟨0,(selected h.switches).mpr ⟨h.spare _ _ (fun _ => Nat.zero_le _),zero_closed⟩⟩
    exact hh.bound.antisymm (Nat.lt_of_not_ge fun e =>
      ‹¬ live S T A s› (h.tight.mp (foldPrice.le.mp e)))

theorem frac (hd : 0 < d) (hs : d ∈ S) (ht : d ∈ T) (A : Finset (Fin j)) :
    fracChromaticNumber (Diagram.select G e A) = 3 := by
  have h₁ : HasFold (Diagram.select G e A) d (3*d) := h.tight.mpr ⟨hs,fun _ => ht⟩
  refine ((h₁.ratio hd).trans_eq ?_).antisymm
    (h.lower.trans (fracChromaticNumber_mono le_sup_left))
  push_cast
  field_simp

theorem scales (hd : 0 < d) (hs : d ∈ S) (ht : d ∈ T) :
    TightFold (Diagram.select G e A) s ↔ live S T A s := by
  classical
  rw [foldPrice.tight_iff,h.frac hd hs ht,h.prices]
  split <;> push_cast <;> first | exact iff_of_true rfl ‹_› | exact iff_of_false (by linarith) ‹_›

theorem first (hd : 0 < d) (hs : d ∈ S) (ht : d ∈ T) (hm : ∀ s, 0 < s → s ∈ S → d ≤ s)
    (A : Finset (Fin j)) : FirstFold (Diagram.select G e A) d :=
  ⟨hd,(h.scales hd hs ht).mpr ⟨hs,fun _ => ht⟩,
    fun s hp he => hm s hp ((h.scales hd hs ht).mp he).1⟩

end Installed

theorem isolated (h : Installed (coins d q) (rest d q) D g G e)
    (hd : 0 < d) (hq : 0 < q) (hn : ¬ d ∣ q) (A : Finset (Fin j)) (s : ℕ)
    [Decidable (s ∈ coins d q)] :
    foldPrice (Diagram.select G e A) s =
      (if s ∈ coins d q then 3*s else 3*s+1) + if A = univ ∧ s = q then 1 else 0 := by
  classical
  rw [h.prices]
  have he : s = q → s ∈ coins d q := by rintro rfl; exact second_coin
  simp only [live,rest_iff hd hq hn]
  split_ifs <;> first | omega | tauto

theorem unchanged_first (h : Installed (coins d q) (rest d q) D g G e)
    (hd : 0 < d) (hm : d ≤ q) (A : Finset (Fin j)) :
    FirstFold (Diagram.select G e A) d :=
  h.first hd first_coin first_rest (fun _ => least hm) A

end FracDenom.Parity
