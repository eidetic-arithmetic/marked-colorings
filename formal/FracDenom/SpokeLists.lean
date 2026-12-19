/-
Read and write both layers with the actual symbol names.
An isolated old vertex need not use its full allowance.
-/
import FracDenom.SpokePairs

open SimpleGraph Finset
namespace FracDenom.Spokes
open Excess

variable {V Ω : Type} [DecidableEq Ω] {k m b d s : ℕ} {G : SimpleGraph V}
    {A : State Ω k} {B : V → State Ω k} {X Y : V → Finset Ω}

structure Split (A : State Ω k) (X Y : V → Finset Ω) : Prop where
  inside : ∀ i, X i ⊆ A.val
  outside : ∀ i, Disjoint (Y i) A.val
  equal : ∀ i, (X i).card = (Y i).card

structure Valid (G : SimpleGraph V) (m b d : ℕ) (A : State Ω k)
    (X Y : V → Finset Ω) : Prop extends Split A X Y where
  size : ∀ i, (X i).card ≤ m*d
  edge : ∀ ⦃i j⦄, G.Adj i j →
    k + (Y i ∩ Y j).card ≤ b*d + (X i ∪ X j).card

theorem split (A : State Ω k) (B : V → State Ω k) :
    Split A (lost A B) (gain A B) :=
  ⟨fun _ => sdiff_subset,fun _ => Finset.disjoint_left.mpr
    fun _ h => (mem_sdiff.mp h).2,same A B⟩

theorem Split.lists (h : Split A X Y) :
    ∃ B : V → State Ω k, lost A B = X ∧ gain A B = Y := by
  let L := fun i => (A.val \ X i) ∪ Y i
  have hs (i) : (L i).card = k := by
    rw [show L i = (A.val \ X i) ∪ Y i from rfl,
      card_union_of_disjoint ((h.outside i).symm.mono_left sdiff_subset),
      ← h.equal,card_sdiff_add_card_eq_card (h.inside _),A.property]
  refine ⟨fun i => ⟨L i,hs i⟩,?_,?_⟩
  · funext i; ext x
    change x ∈ A.val \ L i ↔ _
    have ha : x ∈ X i → x ∈ A.val := fun hx => h.inside i hx
    have hb : x ∈ Y i → x ∉ A.val := fun hy => Finset.disjoint_left.mp (h.outside i) hy
    simp [L]; tauto
  funext i; ext x
  change x ∈ L i \ A.val ↔ _
  have hb : x ∈ Y i → x ∉ A.val := fun hy => Finset.disjoint_left.mp (h.outside i) hy
  simp [L]; tauto

theorem decode :
    Fits G m b d A B ↔ Valid G m b d A (lost A B) (gain A B) := by
  constructor
  · intro h
    refine ⟨Spokes.split ..,h.size,fun i j e => ?_⟩
    rw [← outside]; exact Nat.add_le_add_right (h.overlap e) _
  intro h
  refine ⟨fun i => (same _ _ _).symm.trans_le (h.size i),fun i j e => ?_⟩
  have he := h.edge e
  rw [← outside] at he; omega

theorem Valid.encode (h : Valid G m b d A X Y) :
    ∃ B : V → State Ω k, Fits G m b d A B ∧ lost A B = X ∧ gain A B = Y := by
  obtain ⟨B,hx,hy⟩ := h.toSplit.lists
  exact ⟨B,decode.mpr (by rw [hx,hy]; exact h),hx,hy⟩

theorem Valid.independent (h : Split A X Y) (hs : ∀ i, (X i).card = s)
    (hl : s ≤ m*d) (hu : k ≤ b*d+2*s)
    (hx : ∀ ⦃i j⦄, G.Adj i j → Disjoint (X i) (X j))
    (hy : ∀ ⦃i j⦄, G.Adj i j → Disjoint (Y i) (Y j)) :
    Valid G m b d A X Y := by
  refine ⟨h,fun i => (hs i).trans_le hl,fun i j e => ?_⟩
  rw [card_union_of_disjoint (hx e),disjoint_iff_inter_eq_empty.mp (hy e),card_empty,
    hs,hs];omega

variable [Fintype Ω]

theorem lists (hm : 0 < m) (hn : Fintype.card Ω = 2*k+d) :
    Valid G m b d A X Y ↔
    ∃ F : Fold (graph G m b) Ω k, F.colors hub = A.val ∧
      (∀ i, A.val \ F.colors (old i) = X i) ∧
      (∀ i, F.colors (old i) \ A.val = Y i) := by
  constructor
  · intro h
    obtain ⟨B,hB,hx,hy⟩ := h.encode
    obtain ⟨F,hf,he⟩ := hB.fill hm hn
    exact ⟨F,hf,fun i => by rw [he]; exact congrFun hx i,
      fun i => by rw [he]; exact congrFun hy i⟩
  rintro ⟨F,hf,hx,hy⟩
  have he : state F hub = A := Subtype.ext hf
  have h := read hm hn F
  rw [he] at h
  exact (show lost A (fun i => state F (old i)) = X from funext hx) ▸
    (show gain A (fun i => state F (old i)) = Y from funext hy) ▸ decode.mp h

end FracDenom.Spokes
