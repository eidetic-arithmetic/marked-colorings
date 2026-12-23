/-
Finite covers never exhaust an interval with infinitely
many changed folds. Finite changes suffice for approximation
from below on every finite initial interval.
-/
import FracDenom.SpliceOrder

namespace FracDenom.Splice
open Swing

variable {f h u : ℕ → ℕ}

theorem FiniteChange.trans (e : FiniteChange f u) (d : FiniteChange u h) :
    FiniteChange f h := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := d
  exact ⟨max a b,fun s hs => (hb s ((le_max_right ..).trans hs)).trans
    (ha s ((le_max_left ..).trans hs))⟩

theorem long (hf : Price f) (hp : 3 ≤ f 1) (hh : Price h) (he : f ≤ h)
    (hd : ¬FiniteChange f h) : ∃ v : ℕ → ℕ → ℕ,
    v 0 = f ∧ ∀ j, v j < h ∧ Covers (v j) (v (j+1)) := by
  classical
  let A := {u : ℕ → ℕ // Price u ∧ f ≤ u ∧ u ≤ h ∧ FiniteChange f u}
  have ha (u : A) : u.val < h :=
    lt_of_le_of_ne u.property.2.2.1 fun e => hd (e ▸ u.property.2.2.2)
  have hs (u : A) : ∃ v : A, Covers u.val v.val := by
    have hv := hp.trans (u.property.2.1 1)
    obtain ⟨v,w,t⟩ := exists_cover u.property.1 hv hh (ha u)
    exact ⟨⟨v,w.high,u.property.2.1.trans w.strict.le,t,
      u.property.2.2.2.trans (w.finite hv)⟩,w⟩
  choose step hw using hs
  let start : A := ⟨f,hf,le_rfl,he,0,fun _ _ => rfl⟩
  let v (i : ℕ) := Nat.rec (motive := fun _ => A) start (fun _ u => step u) i
  exact ⟨fun i => (v i).val,rfl,fun j => ⟨ha _,hw _⟩⟩

theorem increase (hf : Price f) (hp : 3 ≤ f 1) (hh : Price h) (he : f ≤ h) :
    ∃ v : ℕ → ℕ → ℕ, Monotone v ∧ ∀ j, Approx f h j (v j) := by
  classical
  choose u hw using splice hf hp hh he
  let v (j : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (u 0) (fun i p s => max (p s) (u (i+1) s)) j
  refine ⟨v,monotone_nat_of_le_succ (fun _ _ => le_max_left ..),fun j => ?_⟩
  induction j with
  | zero => exact hw 0
  | succ j ih =>
    let w := hw (j+1)
    refine ⟨ih.price.maximum w.price,fun s => (ih.low s).trans (le_max_left ..),
      fun s => max_le (ih.high s) (w.high s),fun s hs => ?_,?_⟩
    · exact (max_eq_right ((ih.high s).trans_eq (w.initial s hs).symm)).trans (w.initial s hs)
    obtain ⟨a,ha⟩ := ih.last
    obtain ⟨b,hb⟩ := w.last
    refine ⟨max a b,fun s hs => ?_⟩
    change max (v j s) (u (j+1) s) = _
    rw [ha s ((le_max_left ..).trans hs),hb s ((le_max_right ..).trans hs),max_self]

end FracDenom.Splice
