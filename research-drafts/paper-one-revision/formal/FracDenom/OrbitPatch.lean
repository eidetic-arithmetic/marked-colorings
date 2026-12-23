/-
An active set and a fixed collection of background intervals make up one list at each site.
-/
import FracDenom.OrbitCoupling

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}

def Proper (B : Site p → ListAt p a) :=
  ∀ ⦃i j⦄, Neighbors i j → Disjoint (B i).val (B j).val

def bins (a : ℕ) (i : Site p) : Finset (Site p × Fin a) :=
  arc p.h (i+1-(p.h:Site p)) ×ˢ univ

theorem bin_card (a : ℕ) (i : Site p) : (bins a i).card = p.h*a := by
  rw [bins,card_product,arc_card (by have := p.left.room; omega),card_univ,Fintype.card_fin]

def patch (e : Slot p a ≃ Name p a) (i : Site p) (X : Active p) : ListAt p a :=
  ⟨(X.val.disjSum (bins a i)).map e.toEmbedding, by
    rw [card_map,card_disjSum,bin_card,X.property]; rfl⟩

theorem active (e : Slot p a ≃ Name p a) (i : Site p) (X : Active p) (v : Color p) :
    e (.inl v) ∈ (patch e i X).val ↔ v ∈ X.val :=
  (mem_map' e.toEmbedding).trans inl_mem_disjSum

theorem reflected (i j : Site p) : j ∈ arc p.h (i+1-(p.h:Site p)) ↔ i ∈ arc p.h j := by
  constructor
  · intro hv
    obtain ⟨t,ht,rfl⟩ := mem_arc.mp hv
    exact mem_arc.mpr ⟨p.h-(t+1),by omega,by
      rw [Nat.cast_sub (by omega),Nat.cast_succ]; abel⟩
  intro hv
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hv
  exact mem_arc.mpr ⟨p.h-(t+1),by omega,by rw [Nat.cast_sub (by omega),Nat.cast_succ]; abel⟩

theorem bin (e : Slot p a ≃ Name p a) (i : Site p) (X : Active p) (v : Site p × Fin a) :
    e (.inr v) ∈ (patch e i X).val ↔ i ∈ arc p.h v.1 := by
  rw [← reflected]
  exact (mem_map' e.toEmbedding).trans (inr_mem_disjSum.trans
    (mem_product.trans (and_iff_left (mem_univ _))))

theorem misses (h : Neighbors i j) {k : Site p} (hi : i ∈ arc p.h k) : j ∉ arc p.h k := by
  intro hj
  obtain ⟨s,hs,he⟩ := mem_arc.mp hi
  obtain ⟨t,ht,hf⟩ := mem_arc.mp hj
  apply Finset.disjoint_left.mp (Rings.disjoint_of_adj h) (mem_arc.mpr ⟨t,ht,rfl⟩)
  exact mem_arc.mpr ⟨s,hs,by rw [← he,← hf,add_right_comm]⟩

theorem patch_disjoint (e : Slot p a ≃ Name p a) (h : Neighbors i j) (v : Disjoint X.val Y.val) :
    Disjoint (patch e i X).val (patch e j Y).val := by
  rw [Finset.disjoint_left]
  intro x
  obtain ⟨b|u,rfl⟩ := e.surjective x
  · rw [active,active]
    exact fun h₁ h₂ => Finset.disjoint_left.mp v h₁ h₂
  rw [bin,bin]; exact misses h

theorem moving (_hp : 2 ≤ p.h) (e : Slot p a ≃ Name p a) (z : ℕ) (i : Site p) (v : Slot p a) :
    e v ∈ (patch e i (windowAt (pivot p z i))).val ↔ i ∈ small p a z v := by
  rcases v with c|u
  · rw [active,small,active_letter]
    rfl
  exact bin _ _ _ _

end FracDenom.Orbit
