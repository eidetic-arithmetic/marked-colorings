/-
The winding coordinate reads a single named star on all its lists, at every position of the given context.
-/
import FracDenom.ClockAnySwap

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}
variable {t w : Slot h a}

theorem keep_letter [Fintype Ω] [DecidableEq Ω] {A D : Finset Ω}
    (he : A.card = D.card) {x : Ω} (hx : x ∈ A ↔ x ∈ D) :
    ∃ σ : Equiv.Perm Ω, σ x = x ∧ ∀ z, σ z ∈ D ↔ z ∈ A := by
  by_cases ha : x ∈ A
  · exact Pentagon.marked_relabel he ha (hx.mp ha)
  obtain ⟨g,hg,ht⟩ := Pentagon.marked_relabel (A := Aᶜ) (D := Dᶜ)
    (by rw [card_compl,card_compl,he]) (mem_compl.mpr ha) (mem_compl.mpr (mt hx.mpr ha))
  exact ⟨g,hg,by simpa only [mem_compl,not_iff_not] using ht⟩

theorem Chosen.keep (hc : Chosen V e q) (v : Test V)
    (he : f (.inl q) = e (.inl q)) : Chosen V f q := by
  have hv := hc.change v (f.trans e.symm) (by rw [Equiv.trans_apply,he,Equiv.symm_apply_apply])
  rwa [show (f.trans e.symm).trans e = f by ext x; simp] at hv

theorem Chosen.rule (hc : Chosen V e q) (v : Test V) (i : Site h) (L : ListAt h a) :
    V i L ↔ e (.inl q) ∈ L.val := by
  have hp := v.wide
  obtain ⟨y,hy⟩ : ∃ y, q ∈ arc (h-1) y ↔ e (.inl q) ∈ L.val := by
    by_cases hx : e (.inl q) ∈ L.val
    · exact ⟨q,iff_of_true (self_mem (by omega) _) hx⟩
    have ht := front_full (h := h-1) (q+1)
    rw [add_sub_cancel_right] at ht
    exact ⟨q+1,iff_of_false ht hx⟩
  obtain ⟨g,hg,ht⟩ := keep_letter ((patch e i (windowAt y)).property.trans L.property.symm)
    ((active e i (windowAt y) q).trans hy)
  have he : patch (e.trans g) i (windowAt y) = L := by
    apply Subtype.ext
    ext x
    obtain ⟨b,rfl⟩ := (e.trans g).surjective x
    rw [Equiv.trans_apply,ht]
    exact (mem_map' (e.trans g).toEmbedding).trans (mem_map' e.toEmbedding).symm
  have hv := (hc.keep v (f := e.trans g) hg i y).trans hy
  rwa [he] at hv

theorem Test.star (v : Test V) (hw : wind (read ∘ long V 1 r) (period h*size h a) ≠ 0) :
    ∃ x, ∀ i X, V i X ↔ x ∈ X.val := by
  obtain ⟨e,q,hc⟩ := v.choose hw
  exact ⟨e (.inl q),hc.rule v⟩

end FracDenom.OddPal
