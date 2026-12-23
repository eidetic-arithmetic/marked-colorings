/-
At a new vertex exactly one of the designated palette lists loses a name. All other lists gain one.
-/
import FracDenom.OrbitGain
import FracDenom.OrbitPrefix

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}


abbrev ExceptionAt {I : Type} (D : I → ℕ) (E : Finset ℕ) := {k // D k ∈ E}
abbrev Entry {I : Type} (p : Band) (D : I → ℕ) (E : Finset ℕ) :=
  (Color p × Tuples p D) ⊕ ExceptionAt D E

def collapse (x : Color p) : Color p := if x = -1 then 0 else x

def enter (E : Finset ℕ) (x : Color p) (X : Tuples p D) : Entry p D E := .inl (collapse x,X)

noncomputable def largeAt (k : I) : Entry p D E → Finset (Name p (D k))
  | .inl (_,X) => (X k).val
  | .inr w => if k = w.val then lose p (D k) else gain p (D k)

def smallAt (s : ℕ) : Entry p D E → Finset (ZMod (budget p s))
  | .inl (x,_) => offer p s x
  | .inr _ => extraOffer p s

def trial (p : Band) (D : I → ℕ) (E : Finset ℕ) : SimpleGraph (Entry p D E) where
  Adj u v := u ≠ v ∧ (u.isLeft ∨ v.isLeft) ∧ (∀ k, Disjoint (largeAt k u) (largeAt k v)) ∧
    ∀ s, s < p.m → Disjoint (smallAt s u) (smallAt s v)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,fun _ => (h.2.2.1 _).symm,
    fun s hs => (h.2.2.2 s hs).symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

theorem largeAt_enter (E : Finset ℕ) (x : Color p) (X : Tuples p D) (k : I) :
    largeAt k (enter E x X) = (X k).val := rfl

omit [DecidableEq I] in
theorem smallAt_enter (E : Finset ℕ) (x : Color p) (X : Tuples p D) (hs : s < p.m) :
    smallAt s (enter E x X) = offer p s x := by
  change offer p s (collapse x) = _
  unfold collapse
  split_ifs with he
  · rw [he,last_offer hs]
  rfl

theorem enter_hom [Nonempty I] (E : Finset ℕ) {X Y : Extra p × Tuples p D}
    (h : (graph p D).Adj X Y) : (trial p D E).Adj (enter E X.1 X.2) (enter E Y.1 Y.2) := by
  refine ⟨?_,.inl rfl,fun k => h.2.2 k,fun s hs => ?_⟩
  · intro he
    obtain ⟨k⟩ := ‹Nonempty I›
    have hd := h.2.2 k
    have hh : (X.2 k).val = (Y.2 k).val := congrArg (largeAt k) he
    simp only [hh,disjoint_self,bot_eq_empty] at hd
    have hc := (Y.2 k).property
    have := p.right.den
    rw [hd,card_empty,fold] at hc
    omega
  rw [smallAt_enter E _ _ hs,smallAt_enter E _ _ hs]
  exact proper_offer hs h.2.1

omit [DecidableEq I] in
theorem enter_pair (E : Finset ℕ) (X : Tuples p D) :
    enter E (-1:Color p) X = enter E 0 X := by simp [enter,collapse]

end FracDenom.Orbit
