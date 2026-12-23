import CNFMoreRelabel
import CNFMoreInstances
namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP

theorem swap_map_preserves (a b : Fin n) (l : List (Fin n)) (ha : a ∉ l) (hb : b ∉ l) :
    l.map (swapPoint a b) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hxa : x ≠ a := fun h => ha (by simp [h])
    have hxb : x ≠ b := fun h => hb (by simp [h])
    have ha' : a ∉ xs := fun h => ha (by simp [h])
    have hb' : b ∉ xs := fun h => hb (by simp [h])
    simp [List.map_cons,swapPoint,hxa,hxb,ih ha' hb']

/-- Every bijection of two finite named lists of distinct points extends to a
    ground-set permutation. This realizes the symmetry of arbitrary patterns. -/
theorem extend_points (xs ys : List (Fin n))
    (hlen : xs.length = ys.length) (hnx : xs.Nodup) (hny : ys.Nodup) :
    ∃ p : PointRelabel n, xs.map p.f = ys := by
  induction xs generalizing ys with
  | nil =>
      have he : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst ys
      exact ⟨PointRelabel.identity n,rfl⟩
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        have hx := List.nodup_cons.mp hnx
        have hy := List.nodup_cons.mp hny
        obtain ⟨p,hp⟩ := ih ys (by simpa using hlen) hx.2 hy.2
        have hpx : p.f x ∉ ys := by
          intro h
          rw [← hp] at h
          obtain ⟨z,hz,he⟩ := List.mem_map.mp h
          have he' : z = x := by rw [← p.gf z,← p.gf x,he]
          exact hx.1 (by simpa [he'] using hz)
        refine ⟨p.comp (PointRelabel.swap (p.f x) y),?_⟩
        change swapPoint (p.f x) y (p.f x) :: xs.map (fun z => swapPoint (p.f x) y (p.f z)) = y::ys
        have hh : swapPoint (p.f x) y (p.f x) = y := by simp [swapPoint]
        rw [hh]
        change y :: xs.map (swapPoint (p.f x) y ∘ p.f) = y :: ys
        rw [← List.map_map, hp, swap_map_preserves _ _ _ hpx hy.1]

#print axioms extend_points

/-- The two canonical residual one-mark, one-pair cases cover every placement
    of the marked point and distinct pair of ground points. -/
theorem no_arbitrary_pair_core (m i j : Fin 11) (hij : i ≠ j)
    (pin pout : List Step)
    (hin : checkProof n11_e1_pair_core_inside.cnf pin = true)
    (hout : checkProof n11_e1_pair_core_outside.cnf pout = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, clippedDemand [(m,1)] [[i,j]] s ≤ incidence fs s) : False := by
  by_cases hmi : m = i
  · subst m
    obtain ⟨p,hp⟩ := extend_points ([0,1] : List (Fin 11)) [i,j] (by rfl) (by decide) (by simp [hij])
    simp at hp
    apply no_relabelled_cover n11_e1_pair_core_inside p pin hin fs hlen hc
    intro s
    simpa [n11_e1_pair_core_inside,mapMarks,mapLosses,hp.1,hp.2] using hd s
  · by_cases hmj : m = j
    · subst m
      obtain ⟨p,hp⟩ := extend_points ([0,1] : List (Fin 11)) [j,i] (by rfl) (by decide) (by simp [Ne.symm hij])
      simp at hp
      apply no_relabelled_cover n11_e1_pair_core_inside p pin hin fs hlen hc
      intro s
      simpa [n11_e1_pair_core_inside,mapMarks,mapLosses,hp.1,hp.2,clippedDemand,Bool.and_comm] using hd s
    · obtain ⟨p,hp⟩ := extend_points ([0,1,2] : List (Fin 11)) [m,i,j] (by rfl) (by decide) (by simp [hmi,hmj,hij])
      simp at hp
      apply no_relabelled_cover n11_e1_pair_core_outside p pout hout fs hlen hc
      intro s
      simpa [n11_e1_pair_core_outside,mapMarks,mapLosses,hp.1,hp.2.1,hp.2.2] using hd s

#print axioms no_arbitrary_pair_core
end StahlCNFMore
