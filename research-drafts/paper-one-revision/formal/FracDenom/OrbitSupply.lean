/-
Flexible demands on the exceptional vertices allow different copies of a palette to compensate for one another.
-/
import FracDenom.OrbitDivide

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}
variable {f g c : I → ℕ} {n' : ℕ}


def Supply (p : Band) (D : I → ℕ) (E : Finset ℕ) (s n : ℕ) (f : I → ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (A : Entry p D E → Finset Ω),
    Fintype.card Ω ≤ n ∧
    (∀ ⦃u v⦄, (trial p D E).Adj u v → Disjoint (A u) (A v)) ∧
    (∀ X, s ≤ (A (.inl X)).card) ∧ ∀ w : ExceptionAt D E, f w.val ≤ (A (.inr w)).card

theorem Supply.join (h : Supply p D E s n f) (u : Supply p D E t n' g)
    (v : ∀ i, c i ≤ f i + g i) : Supply p D E (s+t) (n+n') c := by
  obtain ⟨Ω,_,A,ha,da,sa,ta⟩ := h
  obtain ⟨W,_,B,hb,db,sb,tb⟩ := u
  refine ⟨Ω ⊕ W,inferInstance,fun x => (A x).disjSum (B x),?_,?_,?_,?_⟩
  · rw [Fintype.card_sum]; omega
  · intro x y e
    rw [Finset.disjoint_left]
    rintro (o|o) hx hy
    · exact Finset.disjoint_left.mp (da e) (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
    exact Finset.disjoint_left.mp (db e) (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy)
  · intro X
    rw [card_disjSum]
    exact Nat.add_le_add (sa _) (sb _)
  intro w
  rw [card_disjSum]
  exact (v _).trans (Nat.add_le_add (ta _) (tb _))

theorem Supply.weaken (h : Supply p D E s n f) (hn : n ≤ n') (hg : ∀ i, g i ≤ f i) :
    Supply p D E s n' g := by
  obtain ⟨Ω,i,A,ha,da,sa,ta⟩ := h
  exact ⟨Ω,i,A,ha.trans hn,da,sa,fun _ => (hg _).trans (ta _)⟩

theorem Supply.sufficient (h : Supply p D E s n f) (he : ∀ w : ExceptionAt D E, s ≤ f w.val) :
    HasFold (trial p D E) s n := by
  obtain ⟨Ω,i,A,ha,da,sa,ta⟩ := h
  have hv (v) : s ≤ (A v).card := by
    cases v with
    | inl X => exact sa X
    | inr w => exact (he w).trans (ta _)
  classical
  obtain ⟨F,-⟩ := Fold.trim A hv da
  exact HasFold.pad ⟨Ω,i,rfl,⟨F⟩⟩ ha

theorem bonus (p : Band) (D : I → ℕ) (E : Finset ℕ) : Supply p D E 0 1 (fun _ => 1) := by
  let A : Entry p D E → Finset Unit := Sum.elim (fun _ => ∅) (fun _ => {()})
  refine ⟨Unit,inferInstance,A,by simp,?_,fun _ => by simp,fun _ => by simp [A]⟩
  rintro (X|w) (Y|u) e <;> simp [A]
  simpa using e.2.1

end FracDenom.Orbit
