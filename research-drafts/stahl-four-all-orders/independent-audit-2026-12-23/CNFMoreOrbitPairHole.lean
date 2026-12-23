import CNFMoreOrbit
namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP

/-- The missing tenth pair-plus-hole orbit is redundant: if the hole excludes
    the marked point and contains the pair, the pair loss already clips the
    demand to zero whenever the hole occurs. -/
theorem pair_hole_redundant (m i j : Fin 11) (h : List (Fin 11))
    (hnd : h.Nodup) (hlen : h.length = 4)
    (hm : m ∉ h) (hi : i ∈ h) (hj : j ∈ h)
    (s : FourSet 11) :
    clippedDemand [(m,1)] [[i,j],h] s = clippedDemand [(m,1)] [[i,j]] s := by
  by_cases hh : h.all s.val
  · have hall := List.all_eq_true.mp hh
    have hsi := hall i hi
    have hsj := hall j hj
    have hmnot : s.val m = false := by
      by_cases hsm : s.val m = true
      · have hsub : ∀ x ∈ m::h, s.val x = true := by
          intro x hx
          rcases List.mem_cons.mp hx with he | he
          · simpa [he] using hsm
          · exact hall x he
        have h5nd : (m::h).Nodup := List.nodup_cons.mpr ⟨hm,hnd⟩
        have hf : (m::h) ⊆ ((List.finRange 11).filter s.val) := by
          intro x hx
          exact List.mem_filter.mpr ⟨List.mem_finRange x,hsub x hx⟩
        have hle := h5nd.length_le_of_subset hf
        rw [← List.countP_eq_length_filter, s.property, List.length_cons, hlen] at hle
        omega
      · cases hs : s.val m <;> simp_all
    simp [clippedDemand,List.countP_cons,List.all_cons,hh,hsi,hsj,hmnot]
  · simp [clippedDemand,List.countP_cons,List.all_cons,hh]

set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Arbitrary marked point, two-element loss support and four-element hole. -/
theorem no_arbitrary_pair_hole (a b c d m i j : Fin 11) (hnd : ([a,b,c,d] : List (Fin 11)).Nodup) (hij : i ≠ j)
    (p_inside_00 : List Step) (h_inside_00 : checkProof n11_e1_pair_hole_inside_00.cnf p_inside_00 = true)
    (p_inside_01 : List Step) (h_inside_01 : checkProof n11_e1_pair_hole_inside_01.cnf p_inside_01 = true)
    (p_inside_10 : List Step) (h_inside_10 : checkProof n11_e1_pair_hole_inside_10.cnf p_inside_10 = true)
    (p_inside_11 : List Step) (h_inside_11 : checkProof n11_e1_pair_hole_inside_11.cnf p_inside_11 = true)
    (p_outside_00 : List Step) (h_outside_00 : checkProof n11_e1_pair_hole_outside_00.cnf p_outside_00 = true)
    (p_outside_01 : List Step) (h_outside_01 : checkProof n11_e1_pair_hole_outside_01.cnf p_outside_01 = true)
    (p_outside_10 : List Step) (h_outside_10 : checkProof n11_e1_pair_hole_outside_10.cnf p_outside_10 = true)
    (p_outside_11 : List Step) (h_outside_11 : checkProof n11_e1_pair_hole_outside_11.cnf p_outside_11 = true)
    (p_outside_12 : List Step) (h_outside_12 : checkProof n11_e1_pair_hole_outside_12.cnf p_outside_12 = true)
    (pin pout : List Step)
    (hin : checkProof n11_e1_pair_core_inside.cnf pin = true)
    (hout : checkProof n11_e1_pair_core_outside.cnf pout = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, clippedDemand [(m,1)] [[i,j],[a,b,c,d]] s ≤ incidence fs s) : False := by
  by_cases h_m_a : m = a
  · subst m
    by_cases h_i_a : i = a
    · subst i
      by_cases h_j_a : j = a
      · subst j
        contradiction
      · by_cases h_j_b : j = b
        · subst j
          obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
          obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
          apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
          intro s
          simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_j_c : j = c
          · subst j
            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,c,b,d] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = c ∧ p.f 2 = b ∧ p.f 3 = d := by simpa using hp
            apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
            intro s
            simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_j_d : j = d
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,d,b,c] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = d ∧ p.f 2 = b ∧ p.f 3 = c := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,j,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = j ∧ p.f 2 = b ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
    · by_cases h_i_b : i = b
      · subst i
        by_cases h_j_a : j = a
        · subst j
          obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
          obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
          apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
          intro s
          simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_j_b : j = b
          · subst j
            contradiction
          · by_cases h_j_c : j = c
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_d : j = d
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,b,d,c] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = d ∧ p.f 3 = c := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,b,j,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = j ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · by_cases h_i_c : i = c
        · subst i
          by_cases h_j_a : j = a
          · subst j
            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,c,b,d] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = c ∧ p.f 2 = b ∧ p.f 3 = d := by simpa using hp
            apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
            intro s
            simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_j_b : j = b
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_c : j = c
              · subst j
                contradiction
              · by_cases h_j_d : j = d
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,c,d,b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = c ∧ p.f 2 = d ∧ p.f 3 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,c,j,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = c ∧ p.f 2 = j ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_i_d : i = d
          · subst i
            by_cases h_j_a : j = a
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,d,b,c] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = d ∧ p.f 2 = b ∧ p.f 3 = c := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_b : j = b
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,b,d,c] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = d ∧ p.f 3 = c := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_c : j = c
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [a,c,d,b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = a ∧ p.f 1 = c ∧ p.f 2 = d ∧ p.f 3 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_d : j = d
                  · subst j
                    contradiction
                  · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,d,j,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = d ∧ p.f 2 = j ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_j_a : j = a
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,i,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = i ∧ p.f 2 = b ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_b : j = b
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,b,i,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = b ∧ p.f 2 = i ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_c : j = c
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,c,i,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = c ∧ p.f 2 = i ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_d : j = d
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [a,d,i,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = a ∧ p.f 1 = d ∧ p.f 2 = i ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_i : j = i
                    · subst j
                      contradiction
                    · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [a,i,j,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = a ∧ p.f 1 = i ∧ p.f 2 = j ∧ p.f 3 = b ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_outside_10 p p_outside_10 h_outside_10 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_outside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
  · by_cases h_m_b : m = b
    · subst m
      by_cases h_i_a : i = a
      · subst i
        by_cases h_j_a : j = a
        · subst j
          contradiction
        · by_cases h_j_b : j = b
          · subst j
            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
            apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
            intro s
            simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_j_c : j = c
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_d : j = d
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,a,d,c] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = d ∧ p.f 3 = c := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,a,j,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = j ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · by_cases h_i_b : i = b
        · subst i
          by_cases h_j_a : j = a
          · subst j
            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
            apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
            intro s
            simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_j_b : j = b
            · subst j
              contradiction
            · by_cases h_j_c : j = c
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,c,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = c ∧ p.f 2 = a ∧ p.f 3 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_d : j = d
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,d,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = d ∧ p.f 2 = a ∧ p.f 3 = c := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,j,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = j ∧ p.f 2 = a ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_i_c : i = c
          · subst i
            by_cases h_j_a : j = a
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_b : j = b
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,c,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = c ∧ p.f 2 = a ∧ p.f 3 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_c : j = c
                · subst j
                  contradiction
                · by_cases h_j_d : j = d
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,c,d,a] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = c ∧ p.f 2 = d ∧ p.f 3 = a := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,c,j,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = c ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = d := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_i_d : i = d
            · subst i
              by_cases h_j_a : j = a
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,a,d,c] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = d ∧ p.f 3 = c := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_b : j = b
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,d,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = d ∧ p.f 2 = a ∧ p.f 3 = c := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_c : j = c
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [b,c,d,a] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = b ∧ p.f 1 = c ∧ p.f 2 = d ∧ p.f 3 = a := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_d : j = d
                    · subst j
                      contradiction
                    · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,d,j,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = d ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = c := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_a : j = a
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,a,i,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = a ∧ p.f 2 = i ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_b : j = b
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,i,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = i ∧ p.f 2 = a ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_c : j = c
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,c,i,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = c ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = d := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_d : j = d
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [b,d,i,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = b ∧ p.f 1 = d ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = c := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · by_cases h_j_i : j = i
                      · subst j
                        contradiction
                      · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [b,i,j,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = b ∧ p.f 1 = i ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_outside_10 p p_outside_10 h_outside_10 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_outside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
    · by_cases h_m_c : m = c
      · subst m
        by_cases h_i_a : i = a
        · subst i
          by_cases h_j_a : j = a
          · subst j
            contradiction
          · by_cases h_j_b : j = b
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_c : j = c
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_d : j = d
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,a,d,b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = d ∧ p.f 3 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,a,j,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = j ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_i_b : i = b
          · subst i
            by_cases h_j_a : j = a
            · subst j
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
              intro s
              simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_j_b : j = b
              · subst j
                contradiction
              · by_cases h_j_c : j = c
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,b,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_d : j = d
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,b,d,a] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = b ∧ p.f 2 = d ∧ p.f 3 = a := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,b,j,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = b ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = d := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_i_c : i = c
            · subst i
              by_cases h_j_a : j = a
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_b : j = b
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,b,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_c : j = c
                  · subst j
                    contradiction
                  · by_cases h_j_d : j = d
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,d,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = d ∧ p.f 2 = a ∧ p.f 3 = b := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,j,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = j ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_i_d : i = d
              · subst i
                by_cases h_j_a : j = a
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,a,d,b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = d ∧ p.f 3 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_b : j = b
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,b,d,a] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = b ∧ p.f 2 = d ∧ p.f 3 = a := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_c : j = c
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [c,d,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = c ∧ p.f 1 = d ∧ p.f 2 = a ∧ p.f 3 = b := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · by_cases h_j_d : j = d
                      · subst j
                        contradiction
                      · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,d,j,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = d ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = b := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_a : j = a
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,a,i,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = a ∧ p.f 2 = i ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_b : j = b
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,b,i,a,d] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = b ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = d := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_c : j = c
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,i,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = i ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · by_cases h_j_d : j = d
                      · subst j
                        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [c,d,i,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = c ∧ p.f 1 = d ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = b := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                      · by_cases h_j_i : j = i
                        · subst j
                          contradiction
                        · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [c,i,j,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                          obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = c ∧ p.f 1 = i ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = b ∧ p.f 5 = d := by simpa using hp
                          apply no_relabelled_cover n11_e1_pair_hole_outside_10 p p_outside_10 h_outside_10 fs hlen hc
                          intro s
                          simpa [n11_e1_pair_hole_outside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · by_cases h_m_d : m = d
        · subst m
          by_cases h_i_a : i = a
          · subst i
            by_cases h_j_a : j = a
            · subst j
              contradiction
            · by_cases h_j_b : j = b
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_c : j = c
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,a,c,b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = c ∧ p.f 3 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_d : j = d
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,a,j,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = j ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_i_b : i = b
            · subst i
              by_cases h_j_a : j = a
              · subst j
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c := by simpa using hp
                apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                intro s
                simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_j_b : j = b
                · subst j
                  contradiction
                · by_cases h_j_c : j = c
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,b,c,a] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = b ∧ p.f 2 = c ∧ p.f 3 = a := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_d : j = d
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,b,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = c := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,b,j,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = b ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = c := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_i_c : i = c
              · subst i
                by_cases h_j_a : j = a
                · subst j
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,a,c,b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = c ∧ p.f 3 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                  intro s
                  simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_b : j = b
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,b,c,a] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = b ∧ p.f 2 = c ∧ p.f 3 = a := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_12 p p_outside_12 h_outside_12 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_12,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_c : j = c
                    · subst j
                      contradiction
                    · by_cases h_j_d : j = d
                      · subst j
                        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,c,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = c ∧ p.f 2 = a ∧ p.f 3 = b := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                      · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,c,j,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = c ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = b := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_i_d : i = d
                · subst i
                  by_cases h_j_a : j = a
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_b : j = b
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,b,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = c := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · by_cases h_j_c : j = c
                      · subst j
                        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [d,c,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = d ∧ p.f 1 = c ∧ p.f 2 = a ∧ p.f 3 = b := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_inside_11 p p_inside_11 h_inside_11 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_inside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                      · by_cases h_j_d : j = d
                        · subst j
                          contradiction
                        · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,j,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                          obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = j ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                          apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
                          intro s
                          simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_j_a : j = a
                  · subst j
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,a,i,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = a ∧ p.f 2 = i ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                    apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                    intro s
                    simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_b : j = b
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,b,i,a,c] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = b ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = c := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · by_cases h_j_c : j = c
                      · subst j
                        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,c,i,a,b] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = c ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = b := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_outside_11 p p_outside_11 h_outside_11 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_outside_11,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                      · by_cases h_j_d : j = d
                        · subst j
                          obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [d,i,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                          obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = d ∧ p.f 1 = i ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                          apply no_relabelled_cover n11_e1_pair_hole_inside_10 p p_inside_10 h_inside_10 fs hlen hc
                          intro s
                          simpa [n11_e1_pair_hole_inside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                        · by_cases h_j_i : j = i
                          · subst j
                            contradiction
                          · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [d,i,j,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                            obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = d ∧ p.f 1 = i ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = b ∧ p.f 5 = c := by simpa using hp
                            apply no_relabelled_cover n11_e1_pair_hole_outside_10 p p_outside_10 h_outside_10 fs hlen hc
                            intro s
                            simpa [n11_e1_pair_hole_outside_10,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_i_a : i = a
          · subst i
            by_cases h_j_a : j = a
            · subst j
              contradiction
            · by_cases h_j_b : j = b
              · subst j
                apply no_arbitrary_pair_core m a b hij pin pout hin hout fs hlen hc
                intro s
                have hh := pair_hole_redundant m a b [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                rw [← hh]
                exact hd s
              · by_cases h_j_c : j = c
                · subst j
                  apply no_arbitrary_pair_core m a c hij pin pout hin hout fs hlen hc
                  intro s
                  have hh := pair_hole_redundant m a c [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                  rw [← hh]
                  exact hd s
                · by_cases h_j_d : j = d
                  · subst j
                    apply no_arbitrary_pair_core m a d hij pin pout hin hout fs hlen hc
                    intro s
                    have hh := pair_hole_redundant m a d [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                    rw [← hh]
                    exact hd s
                  · by_cases h_j_m : j = m
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,a,j,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = j ∧ p.f 3 = b ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_i_b : i = b
            · subst i
              by_cases h_j_a : j = a
              · subst j
                apply no_arbitrary_pair_core m b a hij pin pout hin hout fs hlen hc
                intro s
                have hh := pair_hole_redundant m b a [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                rw [← hh]
                exact hd s
              · by_cases h_j_b : j = b
                · subst j
                  contradiction
                · by_cases h_j_c : j = c
                  · subst j
                    apply no_arbitrary_pair_core m b c hij pin pout hin hout fs hlen hc
                    intro s
                    have hh := pair_hole_redundant m b c [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                    rw [← hh]
                    exact hd s
                  · by_cases h_j_d : j = d
                    · subst j
                      apply no_arbitrary_pair_core m b d hij pin pout hin hout fs hlen hc
                      intro s
                      have hh := pair_hole_redundant m b d [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                      rw [← hh]
                      exact hd s
                    · by_cases h_j_m : j = m
                      · subst j
                        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,b,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                      · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,b,j,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_i_c : i = c
              · subst i
                by_cases h_j_a : j = a
                · subst j
                  apply no_arbitrary_pair_core m c a hij pin pout hin hout fs hlen hc
                  intro s
                  have hh := pair_hole_redundant m c a [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                  rw [← hh]
                  exact hd s
                · by_cases h_j_b : j = b
                  · subst j
                    apply no_arbitrary_pair_core m c b hij pin pout hin hout fs hlen hc
                    intro s
                    have hh := pair_hole_redundant m c b [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                    rw [← hh]
                    exact hd s
                  · by_cases h_j_c : j = c
                    · subst j
                      contradiction
                    · by_cases h_j_d : j = d
                      · subst j
                        apply no_arbitrary_pair_core m c d hij pin pout hin hout fs hlen hc
                        intro s
                        have hh := pair_hole_redundant m c d [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                        rw [← hh]
                        exact hd s
                      · by_cases h_j_m : j = m
                        · subst j
                          obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,c,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                          obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = c ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                          apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                          intro s
                          simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                        · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,c,j,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                          obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = c ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = b ∧ p.f 5 = d := by simpa using hp
                          apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                          intro s
                          simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_i_d : i = d
                · subst i
                  by_cases h_j_a : j = a
                  · subst j
                    apply no_arbitrary_pair_core m d a hij pin pout hin hout fs hlen hc
                    intro s
                    have hh := pair_hole_redundant m d a [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                    rw [← hh]
                    exact hd s
                  · by_cases h_j_b : j = b
                    · subst j
                      apply no_arbitrary_pair_core m d b hij pin pout hin hout fs hlen hc
                      intro s
                      have hh := pair_hole_redundant m d b [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                      rw [← hh]
                      exact hd s
                    · by_cases h_j_c : j = c
                      · subst j
                        apply no_arbitrary_pair_core m d c hij pin pout hin hout fs hlen hc
                        intro s
                        have hh := pair_hole_redundant m d c [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s
                        rw [← hh]
                        exact hd s
                      · by_cases h_j_d : j = d
                        · subst j
                          contradiction
                        · by_cases h_j_m : j = m
                          · subst j
                            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,d,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                            obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = d ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                            apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                            intro s
                            simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                          · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,d,j,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                            obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = d ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = b ∧ p.f 5 = c := by simpa using hp
                            apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                            intro s
                            simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_i_m : i = m
                  · subst i
                    by_cases h_j_a : j = a
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · by_cases h_j_b : j = b
                      · subst j
                        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,b,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                      · by_cases h_j_c : j = c
                        · subst j
                          obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,c,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                          obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = c ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = d := by simpa using hp
                          apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                          intro s
                          simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                        · by_cases h_j_d : j = d
                          · subst j
                            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m,d,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                            obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = d ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = c := by simpa using hp
                            apply no_relabelled_cover n11_e1_pair_hole_inside_01 p p_inside_01 h_inside_01 fs hlen hc
                            intro s
                            simpa [n11_e1_pair_hole_inside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                          · by_cases h_j_m : j = m
                            · subst j
                              contradiction
                            · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,j,a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                              obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = j ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                              apply no_relabelled_cover n11_e1_pair_hole_inside_00 p p_inside_00 h_inside_00 fs hlen hc
                              intro s
                              simpa [n11_e1_pair_hole_inside_00,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_j_a : j = a
                    · subst j
                      obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,a,i,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = i ∧ p.f 3 = b ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                      intro s
                      simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                    · by_cases h_j_b : j = b
                      · subst j
                        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,b,i,a,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                        obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                        apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                        intro s
                        simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                      · by_cases h_j_c : j = c
                        · subst j
                          obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,c,i,a,b,d] (by rfl) (by decide) (by simp_all <;> grind)
                          obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = c ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = b ∧ p.f 5 = d := by simpa using hp
                          apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                          intro s
                          simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                        · by_cases h_j_d : j = d
                          · subst j
                            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,d,i,a,b,c] (by rfl) (by decide) (by simp_all <;> grind)
                            obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = d ∧ p.f 2 = i ∧ p.f 3 = a ∧ p.f 4 = b ∧ p.f 5 = c := by simpa using hp
                            apply no_relabelled_cover n11_e1_pair_hole_outside_01 p p_outside_01 h_outside_01 fs hlen hc
                            intro s
                            simpa [n11_e1_pair_hole_outside_01,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                          · by_cases h_j_m : j = m
                            · subst j
                              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5] : List (Fin 11)) [m,i,a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                              obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ : p.f 0 = m ∧ p.f 1 = i ∧ p.f 2 = a ∧ p.f 3 = b ∧ p.f 4 = c ∧ p.f 5 = d := by simpa using hp
                              apply no_relabelled_cover n11_e1_pair_hole_inside_00 p p_inside_00 h_inside_00 fs hlen hc
                              intro s
                              simpa [n11_e1_pair_hole_inside_00,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                            · by_cases h_j_i : j = i
                              · subst j
                                contradiction
                              · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4, 5, 6] : List (Fin 11)) [m,i,j,a,b,c,d] (by rfl) (by decide) (by simp_all <;> grind)
                                obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5,hh6⟩ : p.f 0 = m ∧ p.f 1 = i ∧ p.f 2 = j ∧ p.f 3 = a ∧ p.f 4 = b ∧ p.f 5 = c ∧ p.f 6 = d := by simpa using hp
                                apply no_relabelled_cover n11_e1_pair_hole_outside_00 p p_outside_00 h_outside_00 fs hlen hc
                                intro s
                                simpa [n11_e1_pair_hole_outside_00,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,hh5,hh6,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s

#print axioms pair_hole_redundant
#print axioms no_arbitrary_pair_hole
end StahlCNFMore
