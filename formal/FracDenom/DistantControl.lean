/-
Transport an entire family of settings through one fixed network.
Logical controls may share labels. Their physical edges are disjoint.
-/
import FracDenom.DistantHost
import FracDenom.DiagramSwitches

open SimpleGraph Finset
namespace FracDenom.Distant.Mount
open Diagram

variable {V U W J : Type} [Fintype U] [DecidableEq U] {p k g d : ℕ}
    (B : Mount V W U p k g d) {F : SimpleGraph V} {e : J → V × V}

def keys (e : J → V × V) (j : J) :=
  (B.pin (e j).1 (e j).2,B.pin (e j).2 (e j).1)

def directions (e : J → V × V) (r : J × Bool) :=
  if r.2 then (e r.1).swap else e r.1

theorem ends (r : J × Bool) :
    endpoint (B.keys e) r = Function.uncurry B.pin (directions e r) := by
  rcases r with ⟨i,_|_⟩ <;> rfl

theorem clear_tip (x : V) (r : J × Bool) : B.tip x ≠ endpoint (B.keys e) r := by
  rw [B.ends]
  exact B.free _ _ _

theorem controls (hi : Function.Injective (directions e))
    (ha : ∀ j, ¬F.Adj (e j).1 (e j).2) : Optional (B.net F) (B.keys e) := by
  refine ⟨fun x y he => ?_,fun j he => ha j ((B.read_test ..).mp he)⟩
  rw [B.ends,B.ends] at he
  exact hi (B.pin_injective he)

theorem optional (h : Optional F e) : Optional (B.net F) (B.keys e) := by
  apply B.controls _ h.absent
  have hd (x : J × Bool) : (directions e x).1 = endpoint e x := by
    rcases x with ⟨i,_|_⟩ <;> rfl
  exact fun x y he => h.independent ((hd x).symm.trans ((congrArg Prod.fst he).trans (hd y)))

theorem star {a : V} {f : J → V} (hi : Function.Injective f) (hd : ∀ i, f i ≠ a)
    (ha : ∀ i, ¬F.Adj (f i) a) :
    Optional (B.net F) (B.keys (fun i => (a,f i))) := by
  apply B.controls _ (fun i e => ha i e.symm)
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  cases u <;> cases v <;> simp [directions] at e
  · exact Prod.ext (hi e) rfl
  · exact (hd _ e.2).elim
  · exact (hd _ e.1).elim
  · exact Prod.ext (hi e) rfl

theorem selected (F : SimpleGraph V) (e : J → V × V) (T : Finset J) :
    B.net (select F e T) = select (B.net F) (B.keys e) T := by
  classical
  induction T using Finset.induction with
  | empty => rw [select_empty,select_empty]
  | insert j T _ ih =>
    rw [select_insert,select_insert,B.single,ih]
    rfl

end FracDenom.Distant.Mount
