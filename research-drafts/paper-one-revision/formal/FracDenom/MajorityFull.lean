/-
Equality in the bound for pairs identifies all free names by their repeated lines.
-/
import FracDenom.MajorityPairs

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

structure Full (P Q : I → ℕ) (M : Finset Ω) (F : Ω → I → I → I → Prop) : Prop where
  all : ∀ a ∈ M, ∃ x ∈ emptyAt P, ∃ y ∈ emptyAt Q, a ∈ stock M F x y
  uniq : ∀ ⦃a b x y⦄, a ∈ stock M F x y → b ∈ stock M F x y → a = b

theorem Cover.full (p : Cover 2 P Q R M F)
    (he : (emptyAt P).card * (emptyAt Q).card = M.card) : Full P Q M F := by
  let S := emptyAt P ×ˢ emptyAt Q
  have hx := p.zero_pos
  have hy := p.rot.zero_pos
  have hu := Nat.mul_pos hx hy
  rw [he] at hu
  obtain ⟨a,-⟩ := card_pos.mp hu
  have : Nonempty Ω := ⟨a⟩
  have hp (v : I × I) (hv : v ∈ S) : ∃ b, b ∈ stock M F v.1 v.2 := by
    obtain ⟨i,j⟩ := mem_product.mp hv
    exact card_pos.mp (p.stock_pos i j)
  choose! f hf using hp
  have hm : Set.MapsTo f (↑S : Set (I × I)) (↑M : Set Ω) :=
    fun _ h => (stock_mem.mp (hf _ h)).1
  have hi : Set.InjOn f (↑S : Set (I × I)) := by
    intro x hx y hy e
    have he := hf x hx
    rw [e] at he
    have hb := stock_dis p.free he (hf y hy)
    exact Prod.ext hb.1 hb.2
  have hs := surjOn_of_injOn_of_card_le f hm hi (by unfold S; rw [card_product,he])
  constructor
  · intro b hb
    obtain ⟨v,hv,rfl⟩ := hs hb
    exact ⟨_,(mem_product.mp hv).1,_,(mem_product.mp hv).2,hf v hv⟩
  intro b c x y hb hc
  obtain ⟨u,hu,rfl⟩ := hs (stock_mem.mp hb).1
  obtain ⟨v,hv,rfl⟩ := hs (stock_mem.mp hc).1
  have eu := stock_dis p.free (hf u hu) hb
  have ev := stock_dis p.free (hf v hv) hc
  exact congrArg f (Prod.ext (eu.1.trans ev.1.symm) (eu.2.trans ev.2.symm))

end FracDenom.Majority
