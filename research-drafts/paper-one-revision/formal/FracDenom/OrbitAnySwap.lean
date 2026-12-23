/-
Every swap fixing the chosen letter preserves the rule. The new list is contained in an old list enlarged by one slot.
-/
import FracDenom.OrbitBeside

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

theorem beside (hp : 2 ≤ p.h) (e : Slot p a ≃ Name p a) (i j : Site p)
    (hw : w ≠ .inl q) (hq : q ∉ X.val) :
    ∃ (Y : Active p) (σ : Equiv.Perm (Back p a)), q ∈ Y.val ∧
      Disjoint (insert (e w) (patch e i X).val) (patch (arrange e σ) j Y).val := by
  obtain ⟨Y,hy,hd,hv⟩ := spare_active hp hw hq
  obtain ⟨σ,hσ⟩ := spare_bins w i j
  refine ⟨Y,σ,hy,Finset.disjoint_right.mpr ?_⟩
  intro x hx
  obtain ⟨c|u,rfl⟩ := (arrange e σ).surjective x
  · rw [active] at hx
    rw [arrange_active,mem_insert,e.injective.eq_iff,active]
    exact fun k => k.elim (Ne.symm (hv c hx)) (Finset.disjoint_right.mp hd hx)
  rw [bin] at hx
  have hu : u ∈ bins a j := mem_product.mpr ⟨(reflected _ _).mpr hx,mem_univ _⟩
  have ht := hσ u hu
  change e (.inr (σ u)) ∉ _
  rw [mem_insert,e.injective.eq_iff,bin,← reflected]
  exact fun k => k.elim ht.2.symm (fun he => ht.1 (mem_product.mpr ⟨he,mem_univ _⟩))

theorem Chosen.exchange (hc : Chosen V e q) (v : Test V)
    (hw : w ≠ .inl q) (ht : t ≠ .inl q) :
    Chosen V ((Equiv.swap w t).trans e) q := by
  apply v.force
  intro i y hi
  by_contra hn
  obtain ⟨l,hl,hu⟩ := OddPal.one_extra w t ((windowAt y).val.disjSum (bins a i))
  have hv : l ≠ .inl q := by rcases hl with rfl|rfl <;> assumption
  obtain ⟨Y,σ,hy,hd⟩ := beside v.wide e i (i+p.h) hv (X := windowAt y) hn
  have hs : (patch ((Equiv.swap w t).trans e) i (windowAt y)).val ⊆
      insert (e l) (patch e i (windowAt y)).val := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
    change e (Equiv.swap w t b) ∈ _
    rw [mem_insert,e.injective.eq_iff]
    exact (mem_insert.mp (hu _ hb)).imp_right (mem_map_of_mem e.toEmbedding)
  exact v.blocked (edges _) (hd.mono_left hs) hi (((hc.rearrange v σ).full v _ _).mpr hy)

theorem Chosen.change (hc : Chosen V e q) (v : Test V)
    (π : Equiv.Perm (Slot p a)) (he : π (.inl q) = .inl q) :
    Chosen V (π.trans e) q := by
  let P : Equiv.Perm (Slot p a) → Prop := fun g => Chosen V (g.trans e) q
  have hv (x y : Slot p a) (hx : x ≠ .inl q) (hy : y ≠ .inl q) : Pentagon.exchange P x y := by
    apply OddPal.step_exchange
    intro g hg
    exact Chosen.exchange hg v hx hy
  exact (OddPal.fix_all hv π he).mp hc

end FracDenom.Orbit
