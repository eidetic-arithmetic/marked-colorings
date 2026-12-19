/-
The full value of the middle layer is attainable. Each selected
setting may carry a different count monoid, with arbitrary holes.
-/
import FracDenom.DiagramIff
import FracDenom.DiagramPrice

open Finset SimpleGraph
namespace FracDenom.Diagram

variable {I J : Type} [Fintype I] {m L : ℕ}

def capacity (J : Type) [Fintype J] := (Fintype.card J).choose (Fintype.card J/2)

theorem middle [Fintype J] (h : Fintype.card I ≤ capacity J) :
    ∃ f : I → Finset J, ∀ i j, f i ⊆ f j → i = j := by
  classical
  let k := Fintype.card J/2
  let S := (univ : Finset J).powersetCard k
  have hs : Fintype.card S = capacity J := by
    simp [S,k,capacity]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq hs.symm)
  refine ⟨fun i => (f i).val,fun i j e => f.injective (Subtype.ext (eq_of_subset_of_card_le e ?_))⟩
  rw [(mem_powersetCard.mp (f i).property).2,(mem_powersetCard.mp (f j).property).2]

theorem multi (S : I → AddSubmonoid (Data m)) (hs : ∀ i, (S i).FG)
    (hb : ∀ i, ∀ p ∈ S i, ∀ k, p.2 k ≤ p.1)
    {f : I → Finset J} (hf : ∀ i j, f i ⊆ f j → i = j) :
    ∃ M : Family J m, Regular M ∧ ∀ i, M (f i) = S i := by
  classical
  choose U hu hu' using fun i => (AddSubmonoid.fg_iff (S i)).mp (hs i)
  let F (T : Finset J) := {p | ∃ i, T ⊆ f i ∧ p ∈ U i}
  let M (T) := AddSubmonoid.closure (F T)
  have sub (T) : F T ⊆ ⋃ i, U i := by
    rintro p ⟨i,_,hp⟩
    exact Set.mem_iUnion.mpr ⟨i,hp⟩
  refine ⟨M,⟨?_,?_,?_⟩,?_⟩
  · intro T W he
    apply AddSubmonoid.closure_mono
    rintro p ⟨i,hx,hp⟩
    exact ⟨i,he.trans hx,hp⟩
  · intro T p hp k
    change p ∈ AddSubmonoid.closure _ at hp
    induction hp using AddSubmonoid.closure_induction with
    | zero => exact le_rfl
    | mem p he =>
      obtain ⟨i,_,hi⟩ := he
      exact hb i p ((hu i) ▸ AddSubmonoid.subset_closure hi) k
    | add x y _ _ hx hy => exact Nat.add_le_add hx hy
  · intro T
    exact (AddSubmonoid.fg_iff _).mpr
      ⟨F T,rfl,(Set.finite_iUnion hu').subset (sub T)⟩
  · intro i
    have he : F (f i) = U i := by
      ext p
      constructor
      · rintro ⟨j,hj,hp⟩
        rwa [hf i j hj]
      · intro hp; exact ⟨i,le_rfl,hp⟩
    unfold M; rw [he,hu]

def Programs (J : Type) [Fintype J] (L : ℕ) (S : I → AddSubmonoid (Data m)) : Prop :=
  ∃ (M : Family J m) (f : I → Finset J), Attainable M L ∧ ∀ i, M (f i) = S i

theorem programs [Fintype J] {S : I → AddSubmonoid (Data m)} (hl : 0 < L)
    (h : Fintype.card I ≤ capacity J) (hs : ∀ i, (S i).FG)
    (hb : ∀ i, ∀ p ∈ S i, ∀ k, p.2 k ≤ p.1) : Programs J L S := by
  obtain ⟨f,hf⟩ := middle h
  obtain ⟨M,hm,he⟩ := multi S hs hb hf
  exact ⟨M,f,hm.realize hl,he⟩

theorem Programs.bound [Fintype J] {S : I → AddSubmonoid (Data m)} (h : Programs J L S)
    (hs : ∀ i j, S i ≤ S j → i = j) : Fintype.card I ≤ capacity J := by
  classical
  obtain ⟨M,f,hm,he⟩ := h
  have hf (i j) (e : f i ⊆ f j) : i = j := by
    apply Eq.symm
    apply hs
    rw [← he,← he]
    exact hm.observable.regular.decreasing e
  have hi : Function.Injective f := fun i j e => hf i j e.subset
  have ha : IsAntichain (· ⊆ ·) (SetLike.coe (univ.image f)) := by
    rintro _ hu _ hv hne hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact hne (congrArg _ (hf i j hx))
  simpa [card_image_of_injective _ hi,capacity] using ha.sperner

end FracDenom.Diagram
