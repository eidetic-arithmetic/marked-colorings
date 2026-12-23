/-
A common optimum converts distinct forced outputs into incomparable
settings, even if arbitrary auxiliary edges are already present.
-/
import FracDenom.Split

open SimpleGraph Finset

namespace FracDenom

variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G H : SimpleGraph V}

def FracColoring.relax (f : FracColoring H) (h : G ≤ H) : FracColoring G where
  w := f.w
  nonneg := f.nonneg
  indep _ e := f.indep _ fun hf => e fun _ hx _ hy hxy a => hf hx hy hxy (h a)
  cover := f.cover

theorem switch_bound [Fintype J] (M : Finset J → SimpleGraph V) (hm : Monotone M)
    (x y : V) (r : ℝ) (v : I → ℝ) (vi : Function.Injective v)
    (choose : I → Finset J)
    (base : ∀ i, fracChromaticNumber (M (choose i)) = r)
    (mass : ∀ i (f : FracColoring (M (choose i))), f.weight = r → eventMass f.w {x} {y} = v i) :
    Fintype.card I ≤ (Fintype.card J).choose (Fintype.card J/2) := by
  classical
  have eq (i j) (e : choose i ⊆ choose j) : i = j := by
    obtain ⟨f,hf⟩ := exists_optimal (M (choose j))
    have ha := hf.trans (base j)
    exact vi ((mass i (f.relax (hm e)) ha).symm.trans (mass j f ha))
  have hi : Function.Injective choose := fun i j e => eq _ _ e.subset
  have hs : IsAntichain (· ⊆ ·) (SetLike.coe (univ.image choose)) := by
    rintro _ ha _ hb hne h
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact hne (congrArg _ (eq i j h))
  simpa [card_image_of_injective _ hi] using hs.sperner

theorem switch_subgraphs (G H : SimpleGraph V) (x y : V) (r : ℝ) (v : I → ℝ)
    (vi : Function.Injective v) (K : I → SimpleGraph V) (hk : ∀ i, K i ≤ H)
    (base : ∀ i, fracChromaticNumber (G ⊔ K i) = r)
    (mass : ∀ i (f : FracColoring (G ⊔ K i)), f.weight = r → eventMass f.w {x} {y} = v i) :
    Fintype.card I ≤ H.edgeSet.ncard.choose (H.edgeSet.ncard/2) := by
  classical
  let M (S : Finset H.edgeSet) := G ⊔ fromEdgeSet (Subtype.val '' (S : Set H.edgeSet))
  let choose (i : I) := univ.filter (fun j : H.edgeSet => j.val ∈ (K i).edgeSet)
  have hm : Monotone M := by
    intro s t h
    exact sup_le_sup_left (fromEdgeSet_mono (Set.image_mono h)) _
  have he (i : I) : M (choose i) = G ⊔ K i := by
    have hh : Subtype.val '' (choose i : Set H.edgeSet) = (K i).edgeSet := by
      ext j
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact (mem_filter.mp ha).2
      · intro hj
        exact ⟨⟨_,edgeSet_mono (hk i) hj⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    unfold M; rw [hh,fromEdgeSet_edgeSet]
  rw [← Set.fintypeCard_eq_ncard]
  apply switch_bound M hm x y r v vi choose
  · intro i; rw [he]; exact base _
  · intro i; rw [he]; exact mass _

omit [DecidableEq V] in
theorem DegLE.matching_size (e : DegLE H 1) : 2*H.edgeSet.ncard ≤ Fintype.card V := by
  classical
  rw [← coe_edgeFinset,Set.ncard_coe_finset,← sum_degrees_eq_twice_card_edges]
  calc
    _ ≤ ∑ _ : V, 1 := by
      apply sum_le_sum
      intro i _
      rw [← card_neighborSet_eq_degree,Set.fintypeCard_eq_ncard]
      exact e i
    _ = _ := by simp

end FracDenom
