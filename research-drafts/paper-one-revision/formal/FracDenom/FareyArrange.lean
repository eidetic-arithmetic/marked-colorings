/-
Extend prescribed images of distinct letters inside and
outside two equal-size sets to a single bijection.
-/
import FracDenom.FareyFollow

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W I : Type} [DecidableEq V] [DecidableEq W] {A : Finset V} {B : Finset W}
    {x : I → V} {y : I → W}

omit [DecidableEq V] in
theorem adjust (e : V ≃ W) (he : A.map e.toEmbedding = B)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ha : ∀ i, x i ∈ A) (hb : ∀ i, y i ∈ B) (S : Finset I) :
    ∃ r : V ≃ W, A.map r.toEmbedding = B ∧ (∀ i ∈ S, r (x i) = y i) ∧
      (∀ z ∉ A, r z = e z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨e,he,by simp,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨r,hr,hu,hv⟩ := ih
    have hs : r (x i) ∈ B := hr ▸ mem_map_of_mem r.toEmbedding (ha _)
    let d := Equiv.swap (r (x i)) (y i)
    refine ⟨r.trans d,?_,?_,?_⟩
    · change A.map (r.toEmbedding.trans d.toEmbedding) = _
      rw [← map_map,hr]
      exact unchanged (iff_of_true hs (hb i))
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact Equiv.swap_apply_left ..
      have hn : j ≠ i := by rintro rfl; contradiction
      exact (Equiv.swap_apply_of_ne_of_ne (r.injective.ne (hx.ne hn))
        ((hu j hj).trans_ne (hy.ne hn))).trans (hu j hj)
    intro z hz
    have hl : r z ∉ B := by rw [← hr]; exact fun h => hz ((mem_map' r.toEmbedding).mp h)
    exact (Equiv.swap_apply_of_ne_of_ne (show r z ≠ r (x i) from fun e => hl (e.symm ▸ hs))
      (show r z ≠ y i from fun e => hl (e.symm ▸ hb i))).trans (hv z hz)

theorem arrange [Fintype V] [Fintype W] [Fintype I] {u : I → V} {v : I → W}
    (hn : Fintype.card V = Fintype.card W) (hc : A.card = B.card)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (ha : ∀ i, x i ∈ A) (hb : ∀ i, y i ∈ B) (hd : ∀ i, u i ∉ A) (hf : ∀ i, v i ∉ B) :
    ∃ e : V ≃ W, A.map e.toEmbedding = B ∧ (∀ i, e (x i) = y i) ∧
      ∀ i, e (u i) = v i := by
  obtain ⟨e,he,-⟩ := PairSets.transport hn hc hc rfl rfl (by rw [inter_self,inter_self,hc])
  obtain ⟨r,hr,hr',-⟩ := adjust e he hx hy ha hb univ
  have hu' : Aᶜ.map r.toEmbedding = Bᶜ := by
    ext b
    obtain ⟨z,rfl⟩ := r.surjective b
    change r.toEmbedding z ∈ _ ↔ r.toEmbedding z ∈ _
    rw [← hr,mem_map',mem_compl,mem_compl,mem_map']
  obtain ⟨d,_,hw,hz⟩ := adjust r hu' hu hv (fun i => mem_compl.mpr (hd i))
    (fun i => mem_compl.mpr (hf i)) univ
  have hh (z) (h : z ∈ A) : d z = r z := hz _ (by simpa)
  refine ⟨d,?_,
    fun i => (hh _ (ha i)).trans (hr' i (mem_univ i)),fun i => hw i (mem_univ i)⟩
  refine eq_of_subset_of_card_le ?_ (by rw [card_map,hc])
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
  exact hr ▸ mem_map.mpr ⟨a,ha,(hh a ha).symm⟩

end FracDenom.Farey
