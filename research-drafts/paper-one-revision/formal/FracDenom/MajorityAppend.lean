/-
Adding a monochromatic coordinate or a changing coordinate to a line of lists.
-/
import FracDenom.MajorityModel

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U : I → Finset Ω} {W : I → I → I → Finset Ω}
variable {x y z a b i j k : I} {t : ℕ} {σ : Equiv.Perm I}

theorem echoes_tag (U : I → Finset Ω) (f : I → I) :
    echoes (fun i => (U i).disjSum {f i}) =
    (echoes U).disjSum (echoes fun i => {f i}) := by
  ext p
  cases p <;> simp only [echo_mem,inl_mem_disjSum,inr_mem_disjSum]

theorem echoes_moving (U : I → Finset Ω) {f : I → I} (hf : Function.Injective f) :
    (echoes fun i => (U i).disjSum {f i}).card = (echoes U).card := by
  have he : (echoes fun i => {f i}) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j h
    obtain ⟨u,v,hn,hu,hv⟩ := echo_mem.mp h
    exact hn (hf ((mem_singleton.mp hu).symm.trans (mem_singleton.mp hv)))
  rw [echoes_tag,he,card_disjSum,card_empty,add_zero]

theorem echoes_fixed (U : I → Finset Ω) (hc : 3 ≤ Fintype.card I) (x : I) :
    (echoes fun i => (U i).disjSum {x}).card = (echoes U).card + 1 := by
  have he : echoes (fun _ : I => {x}) = {x} := by
    ext i
    rw [echo_mem]
    obtain ⟨v,hv⟩ := other hc x
    exact ⟨fun ⟨_,_,_,h,_⟩ => h,fun h => ⟨x,v,hv,h,h⟩⟩
  rw [echoes_tag U (fun _ => x),he,card_disjSum,card_singleton]

omit [Fintype I] in
theorem inf_shift (f : I → ℕ) (i : I) :
    sInf (Set.range fun x => f x+1) = sInf (Set.range f) + 1 := by
  obtain ⟨x,hx⟩ := Nat.sInf_mem (show (Set.range f).Nonempty from ⟨_,i,rfl⟩)
  obtain ⟨y,hy⟩ := Nat.sInf_mem (show (Set.range fun x => f x+1).Nonempty from ⟨_,i,rfl⟩)
  have h₁ := Nat.sInf_le (s := Set.range f) (Set.mem_range_self y)
  have h₂ := Nat.sInf_le (s := Set.range fun x => f x+1) (Set.mem_range_self x)
  exact le_antisymm (hx ▸ h₂) (hy ▸ Nat.add_le_add_right h₁ 1)

end FracDenom.Majority
