/-
The first three starts and the first three entering letters
of a cyclic window can be prescribed independently.
-/
import FracDenom.FareyArrange

open Finset
namespace FracDenom.Farey
open Palettes Rings

variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {x y z : V} {A B : Finset V} {p k : ℕ}

omit [DecidableEq V] [DecidableEq W] in
theorem moved (e : V ≃ W) (h : Change x y A B) :
    Change (e x) (e y) (A.map e.toEmbedding) (B.map e.toEmbedding) := by
  refine ⟨mem_map_of_mem _ h.old,fun u => h.fresh ((mem_map' e.toEmbedding).mp u),
    mem_map_of_mem _ h.used,fun u => h.lost ((mem_map' e.toEmbedding).mp u),?_⟩
  intro f
  obtain ⟨z,rfl⟩ := e.surjective f
  intro hx hy
  exact (mem_map' e.toEmbedding).trans ((h.keep z (fun he => hx (he ▸ rfl))
    (fun he => hy (he ▸ rfl))).trans (mem_map' e.toEmbedding).symm)

omit [DecidableEq V] in
theorem distinct (h : x ≠ y) (e : x ≠ z) (d : y ≠ z) :
    Function.Injective ![x,y,z] := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [h,e,d,h.symm,e.symm,d.symm]

theorem slots [Fintype V] [NeZero p] (hp : Fintype.card V = p) (h : Ratio p k)
    (hk : 3 ≤ k) (ha : A.card = k) {u v : Fin 3 → V}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (ho : ∀ i, u i ∈ A) (hn : ∀ i, v i ∉ A) :
    ∃ e : ZMod p ≃ V, (arc k 0).map e.toEmbedding = A ∧
      ∀ i : Fin 3, e i.val = u i ∧ e (i.val+k : ZMod p) = v i := by
  let r (i : Fin 3) := (i.val : ZMod p)
  let s (i : Fin 3) := r i + k
  have ht := h.room
  have hr : Function.Injective r := fun i j e =>
    Fin.ext (cast_eq (by omega) (by omega) e)
  have hs : Function.Injective s := fun _ _ e => hr (add_right_cancel e)
  have h₁ (i) : r i ∈ arc k (0:ZMod p) := mem_arc.mpr ⟨i.val,by omega,zero_add _⟩
  have h₂ (i) : s i ∉ arc k (0:ZMod p) := by
    intro he
    obtain ⟨j,hj,hh⟩ := mem_arc.mp he
    change 0+j = (i.val : ZMod p)+k at hh
    rw [zero_add,← Nat.cast_add] at hh
    have := cast_eq (by omega) (by omega) hh
    omega
  obtain ⟨e,he,h1,h2⟩ := arrange (by rw [ZMod.card,hp])
    ((arc_card h.lt.le 0).trans ha.symm) hr hu hs hv h₁ ho h₂ hn
  exact ⟨e,he,fun i => ⟨h1 i,h2 i⟩⟩

end FracDenom.Farey
