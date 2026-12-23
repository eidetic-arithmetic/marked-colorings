/-
A switch is silent on a generator precisely when its index
belongs to the generator's label. Full and zero columns implement
the labels alongside the visible columns.
-/
import FracDenom.TrayForever
import FracDenom.TrayFace

open Finset SimpleGraph
namespace FracDenom.Tray
open Diagram

variable {J R V : Type} {m Q d g : ℕ} {M : Family J m}

abbrev Idx (J : Type) (m : ℕ) := Option (J ⊕ Fin m)

def sw (j : J) : Idx J m := some (.inl j)
def vis (i : Fin m) : Idx J m := some (.inr i)
def closedSet (T : Finset J) : Set (Idx J m) := sw '' (T : Set J)

def project (p : Record (Idx J m)) : Data m := (p.1,p.2 ∘ vis)

lemma silence {T : Finset J} {z : Idx J m → ℕ} :
    off (closedSet T) z ↔ ∀ j ∈ T, z (sw j) = 0 := by
  simp [off,closedSet]

namespace Labels

variable [Fintype R] [DecidableEq J] (A : ListOf M R) {T : Finset J}

def label (r : R) : Idx J m → ℕ
  | none => 0
  | some (.inl j) => if j ∈ A.label r then 0 else (A.gen r).1
  | some (.inr i) => (A.gen r).2 i

def box (r : R) := Box.point (A.gen r).1 (label A r) (A.positive r) (by
  rintro (_|j|i)
  · exact Nat.zero_le _
  · simp [label]; split <;> omega
  · exact A.bounded r i)

lemma take (h : Regular M) {p : Record (Idx J m)}
    (hp : p ∈ span (box A)) (ho : off (closedSet T) p.2) : project p ∈ M T := by
  unfold span at hp
  induction hp using AddSubmonoid.closure_induction with
  | zero => exact (M T).zero_mem
  | add p q _ _ hl hr =>
    exact (M T).add_mem (hl fun j hj => (Nat.add_eq_zero_iff.mp (ho j hj)).1)
      (hr fun j hj => (Nat.add_eq_zero_iff.mp (ho j hj)).2)
  | mem p hp =>
    obtain ⟨r,he,hp⟩ := hp
    have hx : p.2 = label A r := funext fun i => (hp i).2.antisymm (hp i).1
    have hy : project p = A.gen r := Prod.ext he
      (funext fun i => congrFun hx (vis i))
    have hh : T ⊆ A.label r := by
      intro j hj
      have h₁ := silence.mp ho j hj
      rw [hx] at h₁
      by_contra hn
      exact (A.positive r).ne' (by simpa [sw,label,hn] using h₁)
    rw [hy]
    exact h.decreasing hh (A.member r)

theorem lift {p : Data m} (hp : p ∈ M T) :
    ∃ z, (p.1,z) ∈ span (box A) ∧ off (closedSet T) z ∧ z ∘ vis = p.2 := by
  obtain ⟨n,hn,he⟩ := (A.span T _).mp hp
  let q (r) : Record (Idx J m) := ((A.gen r).1,label A r)
  have hh : (∑ r, n r • q r) ∈ span (box A) := by
    refine AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _
      (basic (box A) r (fun _ => ⟨le_rfl,le_rfl⟩)) _
  have hu : (∑ r, n r • q r).1 = p.1 := by rw [he,Prod.fst_sum,Prod.fst_sum]; rfl
  refine ⟨_,hu ▸ (show ((∑ r, n r • q r).1,(∑ r, n r • q r).2) ∈ span (box A) from hh),
    silence.mpr ?_,?_⟩
  · intro j hj
    rw [Prod.snd_sum,Finset.sum_apply]
    refine sum_eq_zero fun r _ => ?_
    by_cases h : n r = 0
    · simp [h]
    · simp [q,label,sw,hn r h hj]
  · funext i
    rw [Function.comp_apply,he,Prod.snd_sum,Prod.snd_sum,Finset.sum_apply,Finset.sum_apply]
    rfl

end Labels
end FracDenom.Tray
