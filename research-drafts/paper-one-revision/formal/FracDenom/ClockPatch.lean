/-
An active set and a fixed collection of background intervals make up one list at each site.
-/
import FracDenom.ClockCoupling

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}

def Proper (B : Site h → ListAt h a) :=
  ∀ i, Disjoint (B i).val (B (i+h)).val

def bins (a : ℕ) (i : Site h) : Finset (Site h × Fin a) :=
  arc h (i+1-(h:Site h)) ×ˢ univ

theorem bin_card (a : ℕ) (i : Site h) : (bins a i).card = h*a := by
  rw [bins,card_product,arc_card (by unfold period; omega),card_univ,Fintype.card_fin]

def patch (e : Slot h a ≃ Name h a) (i : Site h) (X : Active h) : ListAt h a :=
  ⟨(X.val.disjSum (bins a i)).map e.toEmbedding, by
    rw [card_map,card_disjSum,bin_card,X.property]; rfl⟩

theorem active (e : Slot h a ≃ Name h a) (i : Site h) (X : Active h) (v : Color h) :
    e (.inl v) ∈ (patch e i X).val ↔ v ∈ X.val :=
  (mem_map' e.toEmbedding).trans inl_mem_disjSum

theorem reflected (i j : Site h) : j ∈ arc h (i+1-(h:Site h)) ↔ i ∈ arc h j := by
  constructor
  · intro hv
    obtain ⟨t,ht,rfl⟩ := mem_arc.mp hv
    exact mem_arc.mpr ⟨h-(t+1),by omega,by
      rw [Nat.cast_sub (by omega),Nat.cast_succ]; abel⟩
  intro hv
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hv
  exact mem_arc.mpr ⟨h-(t+1),by omega,by rw [Nat.cast_sub (by omega),Nat.cast_succ]; abel⟩

theorem bin (e : Slot h a ≃ Name h a) (i : Site h) (X : Active h) (v : Site h × Fin a) :
    e (.inr v) ∈ (patch e i X).val ↔ i ∈ arc h v.1 := by
  rw [← reflected]
  exact (mem_map' e.toEmbedding).trans (inr_mem_disjSum.trans
    (mem_product.trans (and_iff_left (mem_univ _))))

theorem misses (hp : 0 < h) (i j : Site h) (hi : i ∈ arc h j) : i+h ∉ arc h j := by
  rw [← reflected] at hi ⊢
  apply disjoint_left.mp ((adjacent hp).mpr (Or.inl ?_)) hi
  abel

theorem patch_disjoint (hp : 0 < h) (e : Slot h a ≃ Name h a)
    (i : Site h) (v : Disjoint X.val Y.val) :
    Disjoint (patch e i X).val (patch e (i+h) Y).val := by
  rw [Finset.disjoint_left]
  intro x
  obtain ⟨b|u,rfl⟩ := e.surjective x
  · rw [active,active]
    exact fun h₁ h₂ => disjoint_left.mp v h₁ h₂
  rw [bin,bin]; exact misses hp _ _

theorem moving (hp : 3 ≤ h) (e : Slot h a ≃ Name h a) (z : ℕ) (i : Site h) (v : Slot h a) :
    e v ∈ (patch e i (windowAt (pivot h z i))).val ↔ i ∈ small h a z v := by
  rcases v with c|u
  · rw [active,small,active_letter hp]
    rfl
  exact bin _ _ _ _

end FracDenom.OddPal
