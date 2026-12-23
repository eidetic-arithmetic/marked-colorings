/-
A small tree meeting all marks. Either side has at most
floor((N+m-1)/2) vertices, even with repeated marks.
-/
import FracDenom.ExcessSort

open Finset SimpleGraph
namespace FracDenom.Excess

variable {V M W : Type} [Fintype V] [Fintype M] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {a : M → V} {b : M → W} {s : W → Bool}

def Alternates (G : SimpleGraph V) (s : V → Bool) :=
  ∀ ⦃i j⦄, G.Adj i j → s i ≠ s j

omit [Fintype V] in
theorem sides (hg : G.Connected) (hb : ∀ m, ¬ Two.Loop G m) : ∃ s, Alternates G s := by
  obtain ⟨x⟩ := hg.nonempty
  let p (i) := (hg.preconnected x i).some
  refine ⟨fun i => decide ((p i).length % 2 = 0),?_⟩
  intro i j he h
  have hi := Bool.eq_iff_iff.mp h
  simp only [decide_eq_true_eq] at hi
  let w := (p i).append (Walk.cons he (p j).reverse)
  exact hb (w.length/2) ⟨x,w,by
    simp only [w,Walk.length_append,Walk.length_cons,Walk.length_reverse]; omega⟩

theorem neighbor (hc : H.Connected) (hn : 1 < Fintype.card W) (i : W) :
    ∃ j, H.Adj i j := by
  obtain ⟨v,hv⟩ : ∃ v, i ≠ v := by
    by_contra! h
    have := Fintype.card_le_one_iff.mpr (fun a b : W => (h a).symm.trans (h b))
    omega
  obtain ⟨w⟩ := hc.preconnected i v
  cases w with
  | nil => exact (hv rfl).elim
  | cons e _ => exact ⟨_,e⟩

def Spans (G : SimpleGraph V) (a : M → V) (n : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (g : W → V) (b : M → W),
    Fintype.card W = n ∧ H.Connected ∧ (∀ ⦃u v⦄, H.Adj u v → G.Adj (g u) (g v)) ∧
      ∀ i, g (b i) = a i

def Pruned (H : SimpleGraph W) [DecidableRel H.Adj] (b : M → W) :=
  ∀ v, H.degree v = 1 → ∃ i, b i = v

theorem tree (hg : G.Connected) (a : M → V) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (g : W → V) (b : M → W), H.IsTree ∧ Pruned H b ∧
      Fintype.card W ≤ Fintype.card V ∧ (∀ ⦃u v⦄, H.Adj u v → G.Adj (g u) (g v)) ∧
      ∀ i, g (b i) = a i := by
  classical
  have hp : Spans G a (Fintype.card V) :=
    ⟨V,_,G,id,a,rfl,hg,fun _ _ e => e,fun _ => rfl⟩
  have ht : ∃ n, Spans G a n := ⟨_,hp⟩
  obtain ⟨W,t,H,g,b,hw,hc,he,hb⟩ := Nat.find_spec ht
  obtain ⟨T,hT,hh⟩ := hc.exists_isTree_le
  refine ⟨W,t,T,inferInstance,g,b,hh,?_,hw.trans_le (Nat.find_min' ht hp),
    fun _ _ e => he (hT e),hb⟩
  intro v hv
  by_contra! hn
  let A := ({v}ᶜ : Set W)
  let f (i : M) : A := ⟨b i,hn i⟩
  have hl : Fintype.card A < Fintype.card W := Fintype.card_subtype_lt (x := v) (by simp [A])
  apply Nat.find_min ht (hl.trans_eq hw)
  exact ⟨A,inferInstance,T.induce A,fun x => g x.val,f,rfl,
    hh.1.induce_compl_singleton_of_degree_eq_one hv,fun _ _ e => he (hT e),hb⟩

theorem side_count [DecidableRel H.Adj] (h : H.IsTree) (hp : Pruned H b)
    (hs : Alternates H s) (hm : 2 ≤ Fintype.card M) :
    2*(univ.filter fun i => s i).card + 1 ≤ Fintype.card W + Fintype.card M := by
  classical
  let S := univ.filter fun i => s i
  let T := univ.filter fun i => ¬s i
  let B := univ.image b
  by_cases hn : Fintype.card W ≤ 1
  · have he := card_le_univ S
    change 2*S.card+1 ≤ _
    omega
  have hb : H.IsBipartiteWith S T := by
    constructor
    · exact Set.disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
    intro i j he
    have hh := hs he
    simp [S,T]
    cases hi : s i <;> cases hj : s j <;> simp [hi,hj] at hh ⊢
  have he := isBipartiteWith_sum_degrees_eq_card_edges hb
  have hl : 2*S.card ≤ H.edgeFinset.card + Fintype.card M := by
    calc
      _ = ∑ _ ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ S, (H.degree i + if i ∈ B then 1 else 0) := by
        refine sum_le_sum fun i _ => ?_
        have hpos := (H.degree_pos_iff_exists_adj i).mpr (neighbor h.1 (by omega) i)
        split
        · omega
        rename_i hn
        by_contra! hh
        obtain ⟨j,hj⟩ := hp i (by omega)
        exact hn (mem_image.mpr ⟨j,mem_univ _,hj⟩)
      _ ≤ _ := by
        rw [sum_add_distrib,he,← card_filter]
        exact Nat.add_le_add_left (le_trans (card_le_card (show S.filter (· ∈ B) ⊆ B from
          fun _ h => (mem_filter.mp h).2)) (card_image_le.trans_eq card_univ)) _
  have := h.card_edgeFinset
  change 2*S.card+1 ≤ _
  omega

end FracDenom.Excess
