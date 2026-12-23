import CNFMoreOrbit
namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP
set_option maxHeartbeats 0

/-- Every hole at four distinct points lies inside or outside the marked star. -/
theorem no_arbitrary_exception (m a b c d : Fin 11)
    (hnd : ([a,b,c,d] : List (Fin 11)).Nodup)
    (pin pout : List Step)
    (hin : checkProof n11_e1_exception_inside.cnf pin = true)
    (hout : checkProof n11_e1_exception_outside.cnf pout = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, clippedDemand [(m,1)] [[a,b,c,d]] s ≤ incidence fs s) : False := by
  by_cases h_a : a = m
  · subst a
    obtain ⟨p,hp⟩ := extend_points ([0, 4, 5, 6] : List (Fin 11)) [m,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 4 = b ∧ p.f 5 = c ∧ p.f 6 = d := by simpa using hp
    apply no_relabelled_cover n11_e1_exception_inside p pin hin fs hlen hc
    intro t
    simpa [n11_e1_exception_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm] using hd t
  · by_cases h_b : b = m
    · subst b
      obtain ⟨p,hp⟩ := extend_points ([0, 4, 5, 6] : List (Fin 11)) [m,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
      obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 4 = a ∧ p.f 5 = c ∧ p.f 6 = d := by simpa using hp
      apply no_relabelled_cover n11_e1_exception_inside p pin hin fs hlen hc
      intro t
      simpa [n11_e1_exception_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm] using hd t
    · by_cases h_c : c = m
      · subst c
        obtain ⟨p,hp⟩ := extend_points ([0, 4, 5, 6] : List (Fin 11)) [m,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
        obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 4 = a ∧ p.f 5 = b ∧ p.f 6 = d := by simpa using hp
        apply no_relabelled_cover n11_e1_exception_inside p pin hin fs hlen hc
        intro t
        simpa [n11_e1_exception_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm] using hd t
      · by_cases h_d : d = m
        · subst d
          obtain ⟨p,hp⟩ := extend_points ([0, 4, 5, 6] : List (Fin 11)) [m,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
          obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 4 = a ∧ p.f 5 = b ∧ p.f 6 = c := by simpa using hp
          apply no_relabelled_cover n11_e1_exception_inside p pin hin fs hlen hc
          intro t
          simpa [n11_e1_exception_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm] using hd t
        · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 4, 5] : List (Fin 11)) [m,a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
          obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
          apply no_relabelled_cover n11_e1_exception_outside p pout hout fs hlen hc
          intro t
          simpa [n11_e1_exception_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm] using hd t

#print axioms no_arbitrary_exception
end StahlCNFMore
