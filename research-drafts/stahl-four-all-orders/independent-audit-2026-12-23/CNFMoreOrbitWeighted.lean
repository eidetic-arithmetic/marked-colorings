import CNFMoreOrbit
namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP
set_option maxHeartbeats 0

theorem no_arbitrary_double_pair (m i j : Fin 11) (hij : i ≠ j)
    (pin pout : List Step)
    (hin : checkProof n11_e2_pair_loss_double_inside.cnf pin = true)
    (hout : checkProof n11_e2_pair_loss_double_outside.cnf pout = true)
    (fs : List (Family 11)) (hlen : fs.length = 6)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, clippedDemand [(m,2)] [[i,j]] s ≤ incidence fs s) : False := by
  by_cases hmi : m = i
  · subst m
    obtain ⟨p,hp⟩ := extend_points ([0,1] : List (Fin 11)) [i,j] (by rfl) (by decide) (by simp [hij])
    simp at hp
    apply no_relabelled_cover n11_e2_pair_loss_double_inside p pin hin fs hlen hc
    intro s
    simpa [n11_e2_pair_loss_double_inside,mapMarks,mapLosses,hp.1,hp.2] using hd s
  · by_cases hmj : m = j
    · subst m
      obtain ⟨p,hp⟩ := extend_points ([0,1] : List (Fin 11)) [j,i] (by rfl) (by decide) (by simp [Ne.symm hij])
      simp at hp
      apply no_relabelled_cover n11_e2_pair_loss_double_inside p pin hin fs hlen hc
      intro s
      simpa [n11_e2_pair_loss_double_inside,mapMarks,mapLosses,hp.1,hp.2,clippedDemand,Bool.and_comm] using hd s
    · obtain ⟨p,hp⟩ := extend_points ([0,1,2] : List (Fin 11)) [m,i,j] (by rfl) (by decide) (by simp [hmi,hmj,hij])
      simp at hp
      apply no_relabelled_cover n11_e2_pair_loss_double_outside p pout hout fs hlen hc
      intro s
      simpa [n11_e2_pair_loss_double_outside,mapMarks,mapLosses,hp.1,hp.2.1,hp.2.2] using hd s


#print axioms no_arbitrary_double_pair

theorem no_arbitrary_split_pair (m q a b : Fin 11) (hmq : m ≠ q) (hab : a ≠ b)
    (p_both : List Step) (h_both : checkProof n11_e2_pair_loss_split_both.cnf p_both = true)
    (p_neither : List Step) (h_neither : checkProof n11_e2_pair_loss_split_neither.cnf p_neither = true)
    (p_one : List Step) (h_one : checkProof n11_e2_pair_loss_split_one.cnf p_one = true)
    (fs : List (Family 11)) (hlen : fs.length = 6)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, clippedDemand [(m,1),(q,1)] [[a,b]] s ≤ incidence fs s) : False := by
  by_cases h_a_m : a = m
  · subst a
    by_cases h_b_m : b = m
    · subst b
      contradiction
    · by_cases h_b_q : b = q
      · subst b
        obtain ⟨p,hp⟩ := extend_points ([0, 1] : List (Fin 11)) [m,q] (by rfl) (by decide) (by simp_all <;> grind)
        obtain ⟨hh0,hh1⟩ : p.f 0 = m ∧ p.f 1 = q := by simpa using hp
        apply no_relabelled_cover n11_e2_pair_loss_split_both p p_both h_both fs hlen hc
        intro s
        simpa [n11_e2_pair_loss_split_both,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m,q,b] (by rfl) (by decide) (by simp_all <;> grind)
        obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = q ∧ p.f 2 = b := by simpa using hp
        apply no_relabelled_cover n11_e2_pair_loss_split_one p p_one h_one fs hlen hc
        intro s
        simpa [n11_e2_pair_loss_split_one,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
  · by_cases h_a_q : a = q
    · subst a
      by_cases h_b_m : b = m
      · subst b
        obtain ⟨p,hp⟩ := extend_points ([0, 1] : List (Fin 11)) [m,q] (by rfl) (by decide) (by simp_all <;> grind)
        obtain ⟨hh0,hh1⟩ : p.f 0 = m ∧ p.f 1 = q := by simpa using hp
        apply no_relabelled_cover n11_e2_pair_loss_split_both p p_both h_both fs hlen hc
        intro s
        simpa [n11_e2_pair_loss_split_both,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · by_cases h_b_q : b = q
        · subst b
          contradiction
        · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [q,m,b] (by rfl) (by decide) (by simp_all <;> grind)
          obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = q ∧ p.f 1 = m ∧ p.f 2 = b := by simpa using hp
          apply no_relabelled_cover n11_e2_pair_loss_split_one p p_one h_one fs hlen hc
          intro s
          simpa [n11_e2_pair_loss_split_one,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
    · by_cases h_b_m : b = m
      · subst b
        obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [m,q,a] (by rfl) (by decide) (by simp_all <;> grind)
        obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = m ∧ p.f 1 = q ∧ p.f 2 = a := by simpa using hp
        apply no_relabelled_cover n11_e2_pair_loss_split_one p p_one h_one fs hlen hc
        intro s
        simpa [n11_e2_pair_loss_split_one,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
      · by_cases h_b_q : b = q
        · subst b
          obtain ⟨p,hp⟩ := extend_points ([0, 1, 2] : List (Fin 11)) [q,m,a] (by rfl) (by decide) (by simp_all <;> grind)
          obtain ⟨hh0,hh1,hh2⟩ : p.f 0 = q ∧ p.f 1 = m ∧ p.f 2 = a := by simpa using hp
          apply no_relabelled_cover n11_e2_pair_loss_split_one p p_one h_one fs hlen hc
          intro s
          simpa [n11_e2_pair_loss_split_one,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s
        · by_cases h_b_a : b = a
          · subst b
            contradiction
          · obtain ⟨p,hp⟩ := extend_points ([0, 1, 2, 3] : List (Fin 11)) [m,q,a,b] (by rfl) (by decide) (by simp_all <;> grind)
            obtain ⟨hh0,hh1,hh2,hh3⟩ : p.f 0 = m ∧ p.f 1 = q ∧ p.f 2 = a ∧ p.f 3 = b := by simpa using hp
            apply no_relabelled_cover n11_e2_pair_loss_split_neither p p_neither h_neither fs hlen hc
            intro s
            simpa [n11_e2_pair_loss_split_neither,mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,hh0,hh1,hh2,hh3,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s

#print axioms no_arbitrary_split_pair
end StahlCNFMore
