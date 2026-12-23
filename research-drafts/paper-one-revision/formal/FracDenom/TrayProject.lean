/-
Observe one coordinate after setting any subset of the others.
A single available positive degree through the cutoff determines
all minimum prices, including those beyond the cutoff.
-/
import FracDenom.TrayGraph

open SimpleGraph
namespace FracDenom.Tray
open Guard (Runs)

variable {J V : Type} [Fintype V] [DecidableEq V] {P : Rack J V} {A : Set J}
    {S : Table J} {d g Q s v : ℕ} {j : J}

def view (S : Table J) (A : Set J) (j : J) : Guard.Table := fun s z =>
  ∃ w, (s,w) ∈ S ∧ off A w ∧ w j = z

def live (S : Table J) (A : Set J) (s : ℕ) := ∃ w, (s,w) ∈ S ∧ off A w

namespace Rack.Works

variable (h : P.Works S Q d g)
include h

theorem runs (hj : j ∉ A) : Runs (P.graph A) (P.x j) (P.y j) (view S A j) Q d g := by
  classical
  refine ⟨h.separate j j,fun e => hj ((h.marked A j).mp e),h.connected _,?_,?_,h.lower _,?_,?_⟩
  · rw [← h.toggle]; exact h.degree _
  · rw [← h.toggle]; exact h.wide _
  · intro s z
    constructor
    · rintro ⟨Ω,i,k,f,hc,he⟩
      obtain ⟨-,hh,ha⟩ := h.sound hc f
      exact ⟨P.values f,hh,ha,he ()⟩
    · rintro ⟨z,hz,ha,rfl⟩
      exact (h.complete hz ha).pair j
  · intro s hs hu z hz
    let w (k : J) := if j = k then z else 0
    have he : off A w := fun i hi => ite_eq_right (fun e : j = i => hj (e ▸ hi))
    have hw (k) : w k ≤ s := by unfold w; split <;> omega
    simpa [w] using (h.spare hs hu hw he).pair j

theorem applies : HasFold (P.graph A) s (3*s) ↔ live S A s := by
  classical
  constructor
  · rintro ⟨Ω,i,hc,⟨f⟩⟩
    exact ⟨_,(h.sound hc f).2⟩
  · rintro ⟨z,hz,ha⟩
    exact (h.complete hz ha).fold

theorem frac (hv : 0 < v) (he : live S A v) : fracChromaticNumber (P.graph A) = 3 := by
  refine (((h.applies.mpr he).ratio hv).trans_eq ?_).antisymm (h.lower _)
  push_cast
  field_simp

theorem prices (hv : 0 < v) (hu : v ≤ Q) (he : live S A v) (s : ℕ)
    [Decidable (live S A s)] :
    foldPrice (P.graph A) s = if live S A s then 3*s else 3*s+1 := by
  classical
  split
  · have hl := foldPrice.lower (P.graph A) s
    rw [h.frac hv he] at hl
    exact (h.applies.mpr ‹_›).bound.antisymm (by exact_mod_cast hl)
  refine le_antisymm ?_ (Nat.lt_of_not_ge fun e =>
    ‹¬ live S A s› (h.applies.mp (foldPrice.le.mp e)))
  have hr := Nat.mod_lt s hv
  have hp : HasFold (P.graph A) (s%v) (3*(s%v)+1) := by
    by_cases hz : s%v = 0
    · rw [hz]; exact HasFold.zero ..
    · exact (h.spare (z := 0) (Nat.pos_of_ne_zero hz) (hr.le.trans hu)
        (fun _ => Nat.zero_le _) (fun _ _ => rfl)).fold
  have hb := hp.add ((h.applies.mpr he).mul (s/v))
  rw [mul_comm (s/v) v,Nat.mod_add_div] at hb
  apply hb.bound.trans_eq
  rw [add_right_comm,mul_left_comm (s/v),mul_comm (s/v),← mul_add,Nat.mod_add_div]

theorem first_fold (hv : 0 < v) (he : live S A v)
    (hl : ∀ s, 0 < s → live S A s → v ≤ s) : FirstFold (P.graph A) v := by
  refine ⟨hv,⟨_,h.applies.mpr he,by rw [h.frac hv he]; push_cast; rfl⟩,?_⟩
  intro s hs ht
  have hc := foldPrice.tight_iff.mp ht
  rw [h.frac hv he] at hc
  apply hl s hs
  apply h.applies.mp
  rw [← show foldPrice (P.graph A) s = 3*s by exact_mod_cast hc]
  exact foldPrice.has ..

end Rack.Works
end FracDenom.Tray
