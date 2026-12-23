/-
Alternating sectors along the path. Closing the last contact
compares a sum of term counts with the size of a sector.
-/
import FracDenom.BranchArm

open Finset
namespace FracDenom.Branch

variable {B Ω : Type} {n s : ℕ}

def turn (p r : B) (j : ℕ) := if j % 2 = 0 then p else r

def before (T : Fin n → Finset Ω) (j : ℕ) :=
  ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), (T i).card

theorem more (T : Fin n → Finset Ω) (i : Fin n) :
    before T (i.val+1) = (T i).card + before T i.val := by
  have he : univ.filter (fun j : Fin n => j.val < i.val+1) =
      insert i (univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [before,before,he,sum_insert (by simp)]

namespace Contacts.Reads
variable [DecidableEq Ω] {C : Contacts B n} {A : B → Finset Ω} {T : Fin n → Finset Ω}
    (h : C.Reads A s T)

include h

omit [DecidableEq Ω] in
theorem next (i : ℕ) :
    Sectors s (A (turn C.p C.r (i+1))) (A C.q) (A (turn C.p C.r i)) := by
  unfold turn
  split_ifs <;> first | exact h.sectors | exact h.sectors.flip | omega

theorem track (j : Fin (n+1)) (H : Finset Ω) (hh : H.card = s) :
    C.Track A s j H ↔ (H ∩ A (turn C.p C.r j.val)).card ≤ before T j.val := by
  induction j using Fin.induction generalizing H with
  | zero =>
    rw [start,h.sectors.initial hh]
    simp [turn,before]
  | succ i ih =>
    rw [advance,Fin.val_succ,more,← (h.next i.val).add hh]
    refine exists_congr fun F => and_congr_right fun hf => and_congr_right fun _ => ?_
    rw [h.arm i _ hf,ih F hf,and_comm]
    rfl

theorem check [DecidableEq B] (e : C.last = turn C.p C.r n) :
    C.tree.Accepts A s ↔ s ≤ ∑ i, (T i).card := by
  have hc : (A C.last).card = s := by
    rw [e,turn]
    split
    · exact h.sectors.pc
    · exact h.sectors.rc
  rw [finish,h.track _ _ hc,Fin.val_last,← e,inter_self,hc]
  simp [before]

end Contacts.Reads
end FracDenom.Branch
