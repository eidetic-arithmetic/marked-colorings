/-
Combining finitely many copies of a single test. The relation
may depend on the girth, but every copy used at that girth
has the same relation. This matters for the distance tests.
-/
import FracDenom.TableGlue

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Paste

def UnitAt (f : ℕ → ℕ) (t g d m : ℕ) {I : Type} (R : (I → Palette (f t) t) → Prop) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ m ∧ Test G a f t R

def BuiltAt (f : ℕ → ℕ) (t g d m : ℕ) {I : Type} (R : (I → Palette (f t) t) → Prop) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ m ∧ Floor G f ∧ Test G a f t R

variable {I J K : Type} {f : ℕ → ℕ} {t g d e m n : ℕ}
    {Q : (I → Palette (f t) t) → Prop} {R : (J → Palette (f t) t) → Prop}

theorem BuiltAt.unit (h : BuiltAt f t g d m Q) : UnitAt f t g d m Q := by
  obtain ⟨V,i,G,a,c,o,_,j⟩ := h
  exact ⟨V,i,G,a,c,o,j⟩

theorem BuiltAt.relax (h : BuiltAt f t g d m Q) (hd : d ≤ e) (hm : m ≤ n) :
    BuiltAt f t g e n Q := by
  obtain ⟨V,i,G,a,c,o,hf,j⟩ := h
  exact ⟨V,i,G,a,{c with degree := fun u => (c.degree u).trans hd},o.trans hm,hf,j⟩

theorem BuiltAt.one [Nonempty J] (h : BuiltAt f t g d m Q)
    (k : UnitAt f t (g+1) e n R) {σ : J → I} (i : Function.Injective σ) :
    BuiltAt f t g (d+e) (m+n) (fun X => Q X ∧ R (X ∘ σ)) := by
  classical
  obtain ⟨V,l,G,a,p,hV,hf,j⟩ := h
  obtain ⟨W,r,H,b,q,hW,u⟩ := k
  exact ⟨_,inferInstance,_,_,p.attach q i,(Paste.order (V := V) (b := b)).trans (Nat.add_le_add hV hW),
    hf.attach H _ b,join_tests p q i j u⟩

theorem BuiltAt.many [Nonempty J] (h : BuiltAt f t g d m Q)
    (k : UnitAt f t (g+1) e n R) (S : Finset K)
    (σ : K → J → I) (hi : ∀ x ∈ S, Function.Injective (σ x)) :
    BuiltAt f t g (d+S.card*e) (m+S.card*n) (fun X => Q X ∧ ∀ x ∈ S, R (X ∘ σ x)) := by
  classical
  induction S using Finset.induction with
  | empty => simpa
  | insert x S hx ih =>
    have hu := (ih (fun y hy => hi y (mem_insert_of_mem hy))).one k (hi x (mem_insert_self ..))
    rw [card_insert_of_notMem hx,Nat.succ_mul,Nat.succ_mul,← add_assoc,← add_assoc]
    convert hu using 1
    funext X
    simp only [forall_mem_insert]
    apply propext; tauto

theorem BuiltAt.project (h : BuiltAt f t g d m Q) (hn : ∀ s, s ≤ f s)
    {σ : J → I} (hi : Function.Injective σ) :
    BuiltAt f t g d m (fun Z => ∃ X, Q X ∧ X ∘ σ = Z) := by
  classical
  obtain ⟨V,i,G,a,p,hV,hf,j⟩ := h
  refine ⟨V,i,G,a ∘ σ,p.thin hi,hV,hf,?_,?_⟩
  · intro X
    simp only [supports_thin,j.atPrice]
  intro s l hs ht X
  have : Nonempty (Palette l s) := palette_nonempty ((hn s).trans hs)
  let Y := Function.extend σ X (fun _ => Classical.choice this)
  exact supports_thin.mpr ⟨Y,j.other hs ht _,funext fun x => hi.extend_apply X (fun _ => Classical.choice this) x⟩

end FracDenom.Interpolation
