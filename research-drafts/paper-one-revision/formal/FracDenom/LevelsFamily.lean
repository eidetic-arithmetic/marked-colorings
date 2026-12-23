/-
The levels of an excess function form an increasing family compatible with addition.
-/
import FracDenom.LevelsStrict

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}
variable {T : ℕ → Set ℕ} {i j : ℕ}

structure Family (c : ℕ) (T : ℕ → Set ℕ) : Prop where
  zero : 0 ∈ T 0
  pos : ∃ s > 0, s ∈ T 0
  full : ∀ s, s ∈ T (c-2)
  rise : Monotone T
  plus : ∀ {i j a b}, a ∈ T i → b ∈ T j → a+b ∈ T (i+j)

def Reads (c : ℕ) (f : ℕ → ℕ) (T : ℕ → Set ℕ) :=
  Floor c f ∧ ∀ s i, s ∈ T i ↔ f s ≤ c*s+i

theorem family (hf : Price f) (hr : Reads c f T) (hu : ∀ s, s ∈ T (c-2)) :
    Family c T := by
  have hb := fun s => (hr.2 s _).mp (hu s)
  obtain ⟨p,hp,he⟩ := touch_of_bound hf hr.1 hb
  refine ⟨(hr.2 _ _).mpr (by rw [(series hf).zero]; simp),⟨p,hp,(hr.2 _ _).mpr (by omega)⟩,
    hu,fun i j hij s hs => ?_,?_⟩
  · exact (hr.2 _ _).mpr (((hr.2 _ _).mp hs).trans (Nat.add_le_add_left hij _))
  intro i j a b ha hb
  apply (hr.2 _ _).mpr
  rw [mul_add,add_add_add_comm]
  exact (hf.subadd a b).trans (Nat.add_le_add ((hr.2 _ _).mp ha) ((hr.2 _ _).mp hb))

variable (a : Family c T)

theorem Family.present (a : Family c T) (s : ℕ) : ∃ j, s ∈ T j := ⟨_,a.full s⟩

noncomputable def Family.fee (s : ℕ) : ℕ := by
  classical
  exact Nat.find (a.present s)

theorem Family.at_fee (s : ℕ) : s ∈ T (a.fee s) := by
  classical
  exact Nat.find_spec (a.present s)

theorem Family.low (h : s ∈ T j) : a.fee s ≤ j := by
  classical
  exact Nat.find_min' (a.present s) h

theorem Family.mem (s i : ℕ) : s ∈ T i ↔ a.fee s ≤ i :=
  ⟨a.low,fun e => a.rise e (a.at_fee s)⟩

theorem Family.read : Reads c (fees c a.fee) T := by
  refine ⟨fun _ => Nat.le_add_right ..,fun s i => ?_⟩
  simp [fees,a.mem]

theorem Family.price (hc : 3 ≤ c) : Price (fees c a.fee) := by
  obtain ⟨p,hp,ht⟩ := a.pos
  apply (charges hc (fun s => a.low (a.full s))).mpr
  exact ⟨⟨Nat.eq_zero_of_le_zero (a.low a.zero),
    fun i j => a.low (a.plus (a.at_fee i) (a.at_fee j))⟩,
    ⟨p,hp,Nat.eq_zero_of_le_zero (a.low ht)⟩⟩

theorem exists_iff (hc : 3 ≤ c) :
    (∃ f, Price f ∧ Reads c f T ∧ ∀ s, s ∈ T (c-2)) ↔ Family c T :=
  ⟨fun ⟨_,hf,he,hb⟩ => family hf he hb,fun a => ⟨_,a.price hc,a.read,a.full⟩⟩

end FracDenom.Levels
