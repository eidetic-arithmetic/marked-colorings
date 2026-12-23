/-
A finite presentation by palette rows. Fold-zero requirements
are automatic, even if they list arbitrarily many blank symbols.
-/
import FracDenom.AcrossProduct

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Palettes

variable {M I V : Type} [Fintype M] [DecidableEq M] {p k : ℕ}
    {E : AddSubmonoid (Record M)} {P : I → Layer p k} {a : M → Point P}

structure ListOf (E : AddSubmonoid (Record M)) (a : M → Point P) : Prop where
  each : ∀ i, score a i ∈ E
  covers : ∀ U : AddSubmonoid (Record M), (∀ z ∈ E, z.1 = 0 → z ∈ U) →
    (∀ i, score a i ∈ U) → E ≤ U

theorem Input.list (h : Input p k E) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Layer p k) (a : M → Point P), ListOf E a := by
  classical
  obtain ⟨S,he,hf⟩ := (AddSubmonoid.fg_iff _).mp h.finite
  let F := hf.toFinset
  have hF : AddSubmonoid.closure (F : Set (Record M)) = E := by simpa [F] using he
  let U := F.filter (fun z => 0 < z.1)
  have hx (i : U) : i.val ∈ E := by
    rw [← hF]
    exact AddSubmonoid.subset_closure (mem_filter.mp i.property).1
  have hf (i : U) := h.valid _ (hx i)
  choose X hX hd using fun i => (hf i).lists
  let P (i : U) : Layer p k :=
    ⟨size i.val,i.val.1,(mem_filter.mp i.property).2,(hf i).lower⟩
  let a (j : M) : Point P := fun i => ⟨X i j,hX i j⟩
  have he (i : U) : score a i = i.val := Prod.ext rfl (hd i)
  refine ⟨U,inferInstance,P,a,fun i => he i ▸ hx i,?_⟩
  intro T ht hm
  rw [← hF]
  apply AddSubmonoid.closure_le.mpr
  intro z hz
  rcases (Nat.zero_le z.1).eq_or_lt with hz'|hz'
  · exact ht z (by rw [← hF]; exact AddSubmonoid.subset_closure hz) hz'.symm
  let i : U := ⟨z,mem_filter.mpr ⟨hz,hz'⟩⟩
  change i.val ∈ T
  rw [← he]; exact hm i

omit [DecidableEq M] in
theorem ListOf.nonempty (l : ListOf E a) (hp : ∃ z ∈ E, 0 < z.1) : Nonempty I := by
  by_contra hi
  let U : AddSubmonoid (Record M) := {
    carrier := {z : Record M | z.1 = 0}
    add_mem' := by
      intro x y hx hy
      exact congrArg₂ (·+·) (show x.1 = 0 from hx) (show y.1 = 0 from hy)
    zero_mem' := rfl }
  obtain ⟨z,hz,he⟩ := hp
  exact he.ne' (l.covers U (fun _ _ h => h) (fun i => (hi ⟨i⟩).elim) hz)

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {b : M → V}

theorem ListOf.test (l : ListOf E a) (h : Input p k E) :
    E ≤ laws G b ↔ ∀ i, score a i ∈ laws G b :=
  ⟨fun hd i => hd (l.each i),
   l.covers _ (fun _ hz he => (h.valid _ hz).blank he)⟩

theorem Separates.injective (hs : Separates E) (he : E ≤ laws G b) : Function.Injective b := by
  intro i j hij
  by_contra hn
  obtain ⟨z,hz,w,hw,hd⟩ := hs i j hn
  obtain ⟨Ω,r,d,f,_,hf⟩ := mem.mp (he hz)
  rw [data_of_fold] at hf
  rw [← hf] at hw
  obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  apply hd
  rw [← (mem_filter.mp ho).2]
  simp [membership,hij]

end FracDenom.Tables.Across
