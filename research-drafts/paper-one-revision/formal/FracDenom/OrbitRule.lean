/-
The winding coordinate reads a single named star on all its lists, at every position of the given context.
-/
import FracDenom.OrbitAnySwap

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}
variable {U : Site p → ListAt p a → Prop} {f : Slot p a ≃ Name p a} {q : Color p}
open Pentagon (exchange)
variable {t w : Slot p a}



theorem Chosen.keep (hc : Chosen V e q) (v : Test V)
    (he : f (.inl q) = e (.inl q)) : Chosen V f q := by
  have hv := hc.change v (f.trans e.symm) (by rw [Equiv.trans_apply,he,Equiv.symm_apply_apply])
  rwa [show (f.trans e.symm).trans e = f by ext x; simp] at hv

theorem Chosen.rule (hc : Chosen V e q) (v : Test V) (i : Site p) (L : ListAt p a) :
    V i L ↔ e (.inl q) ∈ L.val := by
  obtain ⟨y,hy⟩ : ∃ y, q ∈ arc p.m y ↔ e (.inl q) ∈ L.val := by
    by_cases hx : e (.inl q) ∈ L.val
    · exact ⟨q,iff_of_true (self_mem p.right.den _) hx⟩
    have ht := front_full (q+1)
    rw [add_sub_cancel_right] at ht
    exact ⟨q+1,iff_of_false ht hx⟩
  obtain ⟨g,hg,ht⟩ := OddPal.keep_letter ((patch e i (windowAt y)).property.trans L.property.symm)
    ((active e i (windowAt y) q).trans hy)
  have he : patch (e.trans g) i (windowAt y) = L := by
    apply Subtype.ext
    ext x
    obtain ⟨b,rfl⟩ := (e.trans g).surjective x
    rw [Equiv.trans_apply,ht]
    exact (mem_map' (e.trans g).toEmbedding).trans (mem_map' e.toEmbedding).symm
  have hv := (hc.keep v (f := e.trans g) hg i y).trans hy
  rwa [he] at hv

theorem Test.star (v : Test V) (hw : wind (read ∘ long V 1 r) (p.q*size p a) ≠ 0) :
    ∃ x, ∀ i X, V i X ↔ x ∈ X.val := by
  obtain ⟨e,q,hc⟩ := v.choose hw
  exact ⟨e (.inl q),hc.rule v⟩

end FracDenom.Orbit
