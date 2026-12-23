/-
Sum over the two signs of each coordinate. Complementation permutes these terms.
-/
import FracDenom.FlagsHalf

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}

def side (k : ℕ) (b : Bool) (f : Finset Letter → ZMod 2) (X : Finset Letter) :=
  f (insert (k,b) X)

def both (k : ℕ) (f : Finset Letter → ZMod 2) := side k true f + side k false f

def sphere : ℕ → (Finset Letter → ZMod 2) → ZMod 2
  | 0, f => f ∅
  | k+1, f => sphere k (both k f)

theorem Face.weak (h : Face k X) (e : k ≤ n) : Face n X :=
  ⟨fun a ha => (h.range a ha).trans_le e,h.safe⟩

theorem Face.omit_last (h : Face k X) (b : Bool) : (k,b) ∉ X :=
  fun e => (lt_irrefl k) (h.range _ e)

theorem Face.extend (h : Face k X) (b : Bool) : Face (k+1) (Insert.insert (k,b) X) :=
  (h.weak (Nat.le_succ k)).insert (x := (k,b)) (Nat.lt_succ_self k) (h.omit_last (!b))

theorem sphere_congr (k : ℕ) (he : ∀ X, Face k X → X.card = k → f X = g X) :
    sphere k f = sphere k g := by
  induction k generalizing f g with
  | zero => exact he ∅ ⟨by simp,by simp⟩ rfl
  | succ k ih =>
    rw [sphere,sphere]
    apply ih
    intro X hx hc
    have hh b := he _ (hx.extend b) (by rw [card_insert_of_notMem (hx.omit_last _),hc])
    exact congrArg₂ (· + ·) (hh true) (hh false)

theorem sphere_add (k : ℕ) (f g : Finset Letter → ZMod 2) :
    sphere k (f+g) = sphere k f+sphere k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have he : both k (f+g) = both k f + both k g := by
      funext X
      simp only [both,Pi.add_apply,side]
      abel
    rw [sphere,sphere,sphere,he,ih]

theorem sphere_rev (k : ℕ) (f : Finset Letter → ZMod 2) : sphere k (rev f) = sphere k f := by
  induction k generalizing f with
  | zero => simp [sphere,rev,bar]
  | succ k ih =>
    have he : both k (rev f) = rev (both k f) := by
      funext X
      simp only [both,Pi.add_apply,side,rev,bar_insert,flip]
      exact add_comm _ _
    rw [sphere,sphere,he,ih]

end FracDenom.Flags
