/-
Single-site rigidity for any nonempty loopless relation on
uniform sets that is invariant under all changes of names.
-/
import FracDenom.TableSeparate

open Finset
namespace FracDenom.Interpolation
variable {n t r : ℕ} {R : Palette n t → Palette n t → Prop}
  {X : Palette n t} {f g : Palette n t → Palette n t}

theorem near_rigid (hn : 2*t < n) (h : symmetricNames R) (hi : ∀ x, ¬R x x)
    (he : ∃ x y, R x y) (hf : respects R f) (hg : respects R g)
    (ha : ∀ Y, Y ≠ X → f Y = g Y) : f X = g X := by
  classical
  obtain ⟨A,B,hab⟩ := he
  have hs : freeOf R {A} := by
    intro U hu V hv
    rw [mem_singleton.mp hu,mem_singleton.mp hv]
    exact hi A
  let T := univ.filter (freeOf R)
  have ha' : {A} ∈ T := mem_filter.mpr ⟨mem_univ _,hs⟩
  obtain ⟨M,hm,hmax⟩ := exists_max_image T card ⟨_,ha'⟩
  have hl : largest R M :=
    ⟨(mem_filter.mp hm).2,fun S hu => hmax S (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
  obtain ⟨Y,hy⟩ := card_pos.mp ((card_pos.mpr (singleton_nonempty _)).trans_le (hl.2 _ hs))
  have hh : together M (f X) (g X) := by
    intro p
    have eq := (inverse_at h hf hl p).trans (inverse_at h hg hl p).symm
    rw [← add_sum_erase _ _ (mem_univ X),← add_sum_erase _ (fun U =>
      if permute p (g U) ∈ M then 1 else 0) (mem_univ X)] at eq
    have hu : ∑ U ∈ univ.erase X, (if permute p (f U) ∈ M then 1 else 0 : ℕ) =
        ∑ U ∈ univ.erase X, (if permute p (g U) ∈ M then 1 else 0 : ℕ) :=
      sum_congr rfl fun U e => by rw [ha U (mem_erase.mp e).1]
    rw [hu] at eq
    simpa using congrArg (· = 1) (Nat.add_right_cancel eq)
  by_contra hn'
  exact hl.1 A ((hh.all hn hn' Y A).mp hy) B ((hh.all hn hn' Y B).mp hy) hab

theorem rigid_double (hn : 2*t < n) (hr : r ≤ t) (hp : 0 < r)
    {u : Twice n t → Palette n t}
    (hu : ∀ X Y, Apart r X.1 Y.1 → Apart r (u X) (u Y)) (x : Palette n t) :
    u (x,false) = u (x,true) := by
  classical
  have hl : t ≤ x.valᶜ.card := by rw [card_compl,Fintype.card_fin,x.property]; omega
  obtain ⟨Y,hy,he⟩ := exists_subset_card_eq hl
  have ha : Apart r x ⟨Y,he⟩ := by
    have hd : Disjoint Y x.val := disjoint_left.mpr fun _ h => mem_compl.mp (hy h)
    simpa only [Apart,sdiff_eq_self_of_disjoint hd,he] using hr
  have hh := near_rigid (R := Apart r) (X := x) (f := fun z => u (z,false))
    (g := fun z => u (z,decide (z = x))) hn
    (fun p _ _ he => permute_apart p hr he) (fun z => by simp [Apart,hp.ne'])
    ⟨_,_,ha⟩ (fun _ _ h => hu _ _ h) (fun _ _ h => hu _ _ h)
    (fun y e => by simp [e])
  simpa using hh

end FracDenom.Interpolation
