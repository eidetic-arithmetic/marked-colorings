/-
Two nested sets of tight folds. Full intervals generate the
smaller set. Positive intervals account for every missing
residue of the larger one.
-/
import FracDenom.TrayForever

open Finset
namespace FracDenom.Parity
open Tray

variable {S T : AddSubmonoid ℕ} {s t z w d B : ℕ}

def scalar (S T : AddSubmonoid ℕ) (s z : ℕ) :=
  z ≤ s ∧ s ∈ S ∧ (z = 0 → s ∈ T)

lemma scalar.add (h : scalar S T s z) (k : scalar S T t w) :
    scalar S T (s+t) (z+w) :=
  ⟨Nat.add_le_add h.1 k.1,S.add_mem h.2.1 k.2.1,fun he =>
    T.add_mem (h.2.2 (Nat.add_eq_zero_iff.mp he).1) (k.2.2 (Nat.add_eq_zero_iff.mp he).2)⟩

structure Rows (S T : AddSubmonoid ℕ) where
  sub : T ≤ S
  full : Finset ℕ
  extra : Finset ℕ
  gen : AddSubmonoid.closure (full : Set ℕ) = T
  pos : ∀ r ∈ full, 0 < r
  more : ∀ r ∈ extra, 0 < r ∧ r ∈ S
  split : ∀ s ∈ S, s ∉ T → ∃ r ∈ extra, ∃ t ∈ T, s = r+t

namespace Rows

variable (C : Rows S T)

def cost := C.full.card + C.extra.card
abbrev Index := ↥C.full ⊕ ↥C.extra

def boxes : C.Index → Box Unit
  | .inl r => Box.above r.val 0 (C.pos r.val r.property) fun _ => Nat.zero_le _
  | .inr r => Box.above r.val (fun _ => 1) (C.more r.val r.property).1
      fun _ => (C.more r.val r.property).1

theorem count : Fintype.card C.Index = C.cost := by simp [Index,cost]

theorem sound {p : Record Unit} (h : p ∈ span C.boxes) :
    scalar S T p.1 (p.2 ()) := by
  unfold span at h
  induction h using AddSubmonoid.closure_induction with
  | zero => exact ⟨le_rfl,S.zero_mem,fun _ => T.zero_mem⟩
  | add _ _ _ _ h k => exact h.add k
  | mem p h =>
    obtain ⟨r|r,he,hp⟩ := h
    · have ht : p.1 ∈ T := by
        rw [← C.gen,he]
        exact AddSubmonoid.subset_closure r.property
      exact ⟨(hp ()).2.trans_eq he.symm,C.sub ht,fun _ => ht⟩
    · have hi : 0 < p.2 () := (hp ()).1
      exact ⟨(hp ()).2.trans_eq he.symm,he.symm ▸ (C.more r.val r.property).2,
        fun e => (hi.ne' e).elim⟩

theorem full_at (h : s ∈ T) (z : ℕ) (hz : z ≤ s) :
    (s,fun _ => z) ∈ span C.boxes := by
  rw [← C.gen] at h
  induction h using AddSubmonoid.closure_induction generalizing z with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hz]
    exact (span C.boxes).zero_mem
  | mem r hr =>
    exact basic C.boxes (.inl ⟨r,hr⟩) (fun _ => ⟨Nat.zero_le _,hz⟩)
  | add a b _ _ ha hb =>
    have hh := (span C.boxes).add_mem (ha (min z a) (by omega)) (hb (z-min z a) (by omega))
    simpa only [Prod.mk_add_mk,Pi.add_def,Nat.add_sub_of_le (min_le_left z a)] using hh

theorem complete (h : scalar S T s z) : (s,fun _ => z) ∈ span C.boxes := by
  by_cases ht : s ∈ T
  · exact C.full_at ht _ h.1
  obtain ⟨r,hr,t,hu,rfl⟩ := C.split s h.2.1 ht
  have hr' := (C.more r hr).1
  have hz : z ≠ 0 := mt h.2.2 ht
  have he : (r,fun _ => min z r) ∈ span C.boxes :=
    basic C.boxes (.inr ⟨r,hr⟩) (fun _ =>
      ⟨le_min (Nat.pos_of_ne_zero hz) hr',min_le_right ..⟩)
  have hh := (span C.boxes).add_mem he (C.full_at hu (z-min z r) (by have := h.1; omega))
  simpa only [Prod.mk_add_mk,Pi.add_def,Nat.add_sub_of_le (min_le_left z r)] using hh

theorem view : Tray.view (span C.boxes) ∅ () = scalar S T := by
  funext s z
  apply propext
  constructor
  · rintro ⟨w,hw,-,rfl⟩; exact C.sound hw
  · exact fun h => ⟨_,C.complete h,by simp [off],rfl⟩

theorem bound (h : ∀ r ∈ C.full, r ≤ B) (k : ∀ r ∈ C.extra, r ≤ B)
    (i : C.Index) : (C.boxes i).scale ≤ B := by
  rcases i with r | r
  · exact h _ r.property
  · exact k _ r.property

end Rows
end FracDenom.Parity
