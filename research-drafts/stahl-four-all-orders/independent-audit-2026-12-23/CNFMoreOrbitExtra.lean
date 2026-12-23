import CNFMoreOrbit
namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- All two-pair patterns, including multiplicity, relative to one marked point. -/
theorem no_arbitrary_two_pair_core (m a b c d : Fin 11) (hab : a ≠ b) (hcd : c ≠ d)
    (p_disjoint_inside : List Step) (h_disjoint_inside : checkProof n11_e1_two_pair_loss_disjoint_inside.cnf p_disjoint_inside = true)
    (p_disjoint_outside : List Step) (h_disjoint_outside : checkProof n11_e1_two_pair_loss_disjoint_outside.cnf p_disjoint_outside = true)
    (p_equal_inside : List Step) (h_equal_inside : checkProof n11_e1_two_pair_loss_equal_inside.cnf p_equal_inside = true)
    (p_equal_outside : List Step) (h_equal_outside : checkProof n11_e1_two_pair_loss_equal_outside.cnf p_equal_outside = true)
    (p_overlap_center : List Step) (h_overlap_center : checkProof n11_e1_two_pair_loss_overlap_center.cnf p_overlap_center = true)
    (p_overlap_leaf : List Step) (h_overlap_leaf : checkProof n11_e1_two_pair_loss_overlap_leaf.cnf p_overlap_leaf = true)
    (p_overlap_outside : List Step) (h_overlap_outside : checkProof n11_e1_two_pair_loss_overlap_outside.cnf p_overlap_outside = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, clippedDemand [(m,1)] [[a,b],[c,d]] s ≤ incidence fs s) : False := by
  by_cases h_a_m : a = m
  · subst a
    by_cases h_b_m : b = m
    · subst b
      by_cases h_c_m : c = m
      · subst c
        by_cases h_d_m : d = m
        · subst d
          contradiction
        · contradiction
      · by_cases h_d_m : d = m
        · subst d
          contradiction
        · by_cases h_d_c : d = c
          · subst d
            contradiction
          · contradiction
    · by_cases h_c_m : c = m
      · subst c
        by_cases h_d_m : d = m
        · subst d
          contradiction
        · by_cases h_d_b : d = b
          · subst d
            obtain ⟨p,hp⟩ := extend_points ([0, 1] : List (Fin 11)) [m, b] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1⟩ : p.f 0 = m ∧ p.f 1 = b := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_equal_inside p p_equal_inside h_equal_inside fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_equal_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, b, d] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = d := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_overlap_center p p_overlap_center h_overlap_center fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_overlap_center,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · by_cases h_c_b : c = b
        · subst c
          by_cases h_d_m : d = m
          · subst d
            obtain ⟨p,hp⟩ := extend_points ([0, 1] : List (Fin 11)) [m, b] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1⟩ : p.f 0 = m ∧ p.f 1 = b := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_equal_inside p p_equal_inside h_equal_inside fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_equal_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_d_b : d = b
            · subst d
              contradiction
            · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, b, d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
              intro s
              simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_d_m : d = m
          · subst d
            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, b, c] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = c := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_overlap_center p p_overlap_center h_overlap_center fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_overlap_center,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_d_b : d = b
            · subst d
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, b, c] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = c := by simpa using hp
              apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
              intro s
              simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_d_c : d = c
              · subst d
                contradiction
              · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, b, c, d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_two_pair_loss_disjoint_inside p p_disjoint_inside h_disjoint_inside fs hlen hc
                intro s
                simpa [n11_e1_two_pair_loss_disjoint_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
  · by_cases h_b_m : b = m
    · subst b
      by_cases h_c_m : c = m
      · subst c
        by_cases h_d_m : d = m
        · subst d
          contradiction
        · by_cases h_d_a : d = a
          · subst d
            obtain ⟨p,hp⟩ := extend_points ([0, 1] : List (Fin 11)) [m, a] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1⟩ : p.f 0 = m ∧ p.f 1 = a := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_equal_inside p p_equal_inside h_equal_inside fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_equal_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, d] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = d := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_overlap_center p p_overlap_center h_overlap_center fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_overlap_center,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · by_cases h_c_a : c = a
        · subst c
          by_cases h_d_m : d = m
          · subst d
            obtain ⟨p,hp⟩ := extend_points ([0, 1] : List (Fin 11)) [m, a] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1⟩ : p.f 0 = m ∧ p.f 1 = a := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_equal_inside p p_equal_inside h_equal_inside fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_equal_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_d_a : d = a
            · subst d
              contradiction
            · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, d] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = d := by simpa using hp
              apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
              intro s
              simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_d_m : d = m
          · subst d
            obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, c] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = c := by simpa using hp
            apply no_relabelled_cover n11_e1_two_pair_loss_overlap_center p p_overlap_center h_overlap_center fs hlen hc
            intro s
            simpa [n11_e1_two_pair_loss_overlap_center,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_d_a : d = a
            · subst d
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, c] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = c := by simpa using hp
              apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
              intro s
              simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_d_c : d = c
              · subst d
                contradiction
              · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, a, c, d] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = c ∧ p.f 3 = d := by simpa using hp
                apply no_relabelled_cover n11_e1_two_pair_loss_disjoint_inside p p_disjoint_inside h_disjoint_inside fs hlen hc
                intro s
                simpa [n11_e1_two_pair_loss_disjoint_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
    · by_cases h_b_a : b = a
      · subst b
        by_cases h_c_m : c = m
        · subst c
          by_cases h_d_m : d = m
          · subst d
            contradiction
          · by_cases h_d_a : d = a
            · subst d
              contradiction
            · contradiction
        · by_cases h_c_a : c = a
          · subst c
            by_cases h_d_m : d = m
            · subst d
              contradiction
            · by_cases h_d_a : d = a
              · subst d
                contradiction
              · contradiction
          · by_cases h_d_m : d = m
            · subst d
              contradiction
            · by_cases h_d_a : d = a
              · subst d
                contradiction
              · by_cases h_d_c : d = c
                · subst d
                  contradiction
                · contradiction
      · by_cases h_c_m : c = m
        · subst c
          by_cases h_d_m : d = m
          · subst d
            contradiction
          · by_cases h_d_a : d = a
            · subst d
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, b] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b := by simpa using hp
              apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
              intro s
              simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_d_b : d = b
              · subst d
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, b, a] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = a := by simpa using hp
                apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
                intro s
                simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, d, a, b] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = d ∧ p.f 2 = a ∧ p.f 3 = b := by simpa using hp
                apply no_relabelled_cover n11_e1_two_pair_loss_disjoint_inside p p_disjoint_inside h_disjoint_inside fs hlen hc
                intro s
                simpa [n11_e1_two_pair_loss_disjoint_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_c_a : c = a
          · subst c
            by_cases h_d_m : d = m
            · subst d
              obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, b] (by rfl) (by decide) (by simp_all <;> grind)
              obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b := by simpa using hp
              apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
              intro s
              simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_d_a : d = a
              · subst d
                contradiction
              · by_cases h_d_b : d = b
                · subst d
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_two_pair_loss_equal_outside p p_equal_outside h_equal_outside fs hlen hc
                  intro s
                  simpa [n11_e1_two_pair_loss_equal_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, a, b, d] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = d := by simpa using hp
                  apply no_relabelled_cover n11_e1_two_pair_loss_overlap_outside p p_overlap_outside h_overlap_outside fs hlen hc
                  intro s
                  simpa [n11_e1_two_pair_loss_overlap_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
          · by_cases h_c_b : c = b
            · subst c
              by_cases h_d_m : d = m
              · subst d
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, b, a] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = a := by simpa using hp
                apply no_relabelled_cover n11_e1_two_pair_loss_overlap_leaf p p_overlap_leaf h_overlap_leaf fs hlen hc
                intro s
                simpa [n11_e1_two_pair_loss_overlap_leaf,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_d_a : d = a
                · subst d
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m, a, b] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b := by simpa using hp
                  apply no_relabelled_cover n11_e1_two_pair_loss_equal_outside p p_equal_outside h_equal_outside fs hlen hc
                  intro s
                  simpa [n11_e1_two_pair_loss_equal_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_d_b : d = b
                  · subst d
                    contradiction
                  · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, b, a, d] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = d := by simpa using hp
                    apply no_relabelled_cover n11_e1_two_pair_loss_overlap_outside p p_overlap_outside h_overlap_outside fs hlen hc
                    intro s
                    simpa [n11_e1_two_pair_loss_overlap_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
            · by_cases h_d_m : d = m
              · subst d
                obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, c, a, b] (by rfl) (by decide) (by simp_all <;> grind)
                obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = c ∧ p.f 2 = a ∧ p.f 3 = b := by simpa using hp
                apply no_relabelled_cover n11_e1_two_pair_loss_disjoint_inside p p_disjoint_inside h_disjoint_inside fs hlen hc
                intro s
                simpa [n11_e1_two_pair_loss_disjoint_inside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
              · by_cases h_d_a : d = a
                · subst d
                  obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, a, b, c] (by rfl) (by decide) (by simp_all <;> grind)
                  obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c := by simpa using hp
                  apply no_relabelled_cover n11_e1_two_pair_loss_overlap_outside p p_overlap_outside h_overlap_outside fs hlen hc
                  intro s
                  simpa [n11_e1_two_pair_loss_overlap_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                · by_cases h_d_b : d = b
                  · subst d
                    obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m, b, a, c] (by rfl) (by decide) (by simp_all <;> grind)
                    obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = b ∧ p.f 2 = a ∧ p.f 3 = c := by simpa using hp
                    apply no_relabelled_cover n11_e1_two_pair_loss_overlap_outside p p_overlap_outside h_overlap_outside fs hlen hc
                    intro s
                    simpa [n11_e1_two_pair_loss_overlap_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
                  · by_cases h_d_c : d = c
                    · subst d
                      contradiction
                    · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3, 4] : List (Fin 11)) [m, a, b, c, d] (by rfl) (by decide) (by simp_all <;> grind)
                      obtain ⟨hh0,hh1,hh2,hh3,hh4⟩ : p.f 0 = m ∧ p.f 1 = a ∧ p.f 2 = b ∧ p.f 3 = c ∧ p.f 4 = d := by simpa using hp
                      apply no_relabelled_cover n11_e1_two_pair_loss_disjoint_outside p p_disjoint_outside h_disjoint_outside fs hlen hc
                      intro s
                      simpa [n11_e1_two_pair_loss_disjoint_outside,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,hh4,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s

#print axioms no_arbitrary_two_pair_core
end StahlCNFMore
