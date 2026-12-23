/-
A swap of boundary symbols in two neighboring disjoint arcs
changes exactly the two prescribed positions on the diagonal.
-/
import FracDenom.ProductCircle

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p k s t : ℕ} [NeZero p]
    {A B A' B' : Finset Ω} {x y : Ω} (h : Ratio p k)

omit [NeZero p] in
theorem boundary {i : ZMod p} (hz : i ≠ 0) (hk : i ≠ k) :
    (k:ZMod p)-1 ∈ arc k i ↔ (k:ZMod p) ∈ arc k i := by
  rw [mem_arc,mem_arc]
  constructor
  · rintro ⟨j,hj,e⟩
    have he : i+((j+1:ℕ):ZMod p) = k := by rw [Nat.cast_succ,← add_assoc,e]; abel
    have hn : j+1 ≠ k := by
      intro ho; rw [ho] at he
      exact hz (by simpa using he)
    exact ⟨j+1,by omega,he⟩
  · rintro ⟨_|j,hj,e⟩
    · exact (hk (by simpa using e)).elim
    rw [Nat.cast_succ,← add_assoc] at e
    exact ⟨j,by omega,eq_sub_of_add_eq e⟩

omit [Fintype Ω] in
theorem rename_two {a b : Ω} (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (ha : a ∈ A) (hb : b ∈ B) :
    ∃ e : Ω ≃ Ω, e a = x ∧ e b = y ∧ A.map e.toEmbedding = A ∧ B.map e.toEmbedding = B := by
  let e := (Equiv.swap a x).trans (Equiv.swap b y)
  have n : ∀ u ∈ A, ∀ v ∈ B, u ≠ v := fun _ hu _ hv h =>
    disjoint_left.mp hd (h ▸ hu) hv
  have ha' := disjoint_right.mp hd hb
  have hy' := disjoint_right.mp hd hy
  have hb' := disjoint_left.mp hd ha
  have hx' := disjoint_left.mp hd hx
  refine ⟨e,?_,?_,?_,?_⟩
  · rw [show e a = _ from rfl,Equiv.trans_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (n _ hx _ hb) (n _ hx _ hy)]
  · rw [show e b = _ from rfl,Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (n _ ha _ hb).symm (n _ hx _ hb).symm,Equiv.swap_apply_left]
  · change A.map ((Equiv.swap a x).toEmbedding.trans (Equiv.swap b y).toEmbedding) = A
    rw [← Finset.map_map,unchanged (iff_of_true ha hx),unchanged (iff_of_false ha' hy')]
  · change B.map ((Equiv.swap a x).toEmbedding.trans (Equiv.swap b y).toEmbedding) = B
    rw [← Finset.map_map,unchanged (iff_of_false hb' hx'),unchanged (iff_of_true hb hy)]

include h

theorem placed (ht : 0 < t) (hn : Fintype.card Ω = p*t)
    (ha : A.card = k*t) (hb : B.card = k*t) (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) :
    ∃ f : Fold (circle p k) Ω (k*t), f.colors 0 = A ∧ f.colors ↑k = B ∧
      ∀ i : ZMod p, i ≠ 0 → i ≠ k → (x ∈ f.colors i ↔ y ∈ f.colors i) := by
  obtain ⟨f,hf,hf'⟩ := paired h (by rw [hn]; exact le_of_eq (by ring)) ha hb hd
  obtain ⟨c,hc⟩ := decode h f hn
  have stock (i : ZMod p) : ∃ o, c o = i := by
    obtain ⟨o,ho⟩ := card_pos.mp (ht.trans_eq (hc.size i).symm)
    exact ⟨o,mem_singleton.mp (mem_bins.mp ho)⟩
  obtain ⟨a,ea⟩ := stock (k-1)
  obtain ⟨b,eb⟩ := stock k
  have ha' : a ∈ A := by
    rw [← hf,hc.read,mem_bins,ea]
    exact mem_arc.mpr ⟨k-1,by have := h.den; omega,by simp [Nat.cast_sub h.den]⟩
  have hb' : b ∈ B := by rw [← hf',hc.read,mem_bins,eb]; exact self_mem h.den _
  obtain ⟨e,he,he',eA,eB⟩ := rename_two hd hx hy ha' hb'
  refine ⟨f.relabel e,by simp [Fold.relabel,hf,eA],by simp [Fold.relabel,hf',eB],?_⟩
  intro i hi hi'
  rw [← he,← he']
  change e.toEmbedding a ∈ (f.colors i).map e.toEmbedding ↔
    e.toEmbedding b ∈ (f.colors i).map e.toEmbedding
  rw [mem_map',mem_map',hc.read,mem_bins,mem_bins,ea,eb]
  exact boundary (p := p) (k := k) (i := i) hi hi'

theorem balanced (hs : 0 < s) (hn : p*s = k*Fintype.card Ω)
    (ha : A.card = s) (hb : B.card = s) (hd : Disjoint A B)
    (ea : Change x y A A') (eb : Change y x B B') :
    ∃ f f' : Fold (circle p k) Ω s,
      f.colors 0 = A ∧ f.colors ↑k = B ∧ f'.colors 0 = A' ∧ f'.colors ↑k = B' ∧
      ∀ i : ZMod p, i ≠ 0 → i ≠ k → f.colors i = f'.colors i := by
  obtain ⟨t,rfl,ht⟩ := Distant.grid_eq h hn
  obtain ⟨f,hf,hf',he⟩ := placed h (Nat.pos_of_mul_pos_left hs) ht ha hb hd ea.old eb.old
  refine ⟨f,f.relabel (Equiv.swap x y),hf,hf',?_,?_,fun i hi hj => (unchanged (he i hi hj)).symm⟩
  · exact (congrArg (Finset.map (Equiv.swap x y).toEmbedding) hf).trans ea.map
  · rw [Equiv.swap_comm]
    exact (congrArg (Finset.map (Equiv.swap y x).toEmbedding) hf').trans eb.map

end FracDenom.Palettes
