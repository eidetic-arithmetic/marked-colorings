import PairPrices
namespace StahlPrices

/-- Positive nonincreasing parts, with their running remaining total and
    current upper cap tracked explicitly. Fuel charges one unit per part. -/
inductive ValidParts : Nat → Nat → Nat → List Nat → Prop
  | nil (fuel cap : Nat) : ValidParts fuel 0 cap []
  | cons {fuel left cap x : Nat} {xs : List Nat}
      (pos : 0 < x) (hle : x ≤ left) (hcap : x ≤ cap)
      (tail : ValidParts fuel (left-x) x xs) :
      ValidParts (fuel+1) left cap (x::xs)

theorem validProfiles_mem {fuel left cap : Nat} {xs : List Nat}
    (h : ValidParts fuel left cap xs) (p : Profile) :
    xs.foldl Profile.add p ∈ partitions fuel left cap p := by
  induction h generalizing p with
  | nil fuel cap =>
    cases fuel <;> simp [partitions]
  | @cons fuel left cap x xs hpos hle hcap ht ih =>
    have hz : left ≠ 0 := by omega
    simp only [partitions, beq_iff_eq, hz, ite_false, List.mem_flatMap]
    refine ⟨x, ?_, ?_⟩
    · simp only [List.mem_map, List.mem_range]
      exact ⟨x-1, by omega, by omega⟩
    · simpa only [List.foldl_cons] using ih (p.add x)

theorem profile_mem_valid {fuel left cap : Nat} {p q : Profile}
    (h : q ∈ partitions fuel left cap p) :
    ∃ xs, ValidParts fuel left cap xs ∧ xs.foldl Profile.add p = q := by
  induction fuel generalizing left cap p q with
  | zero =>
    by_cases hz : left = 0
    · subst left
      simp [partitions] at h
      exact ⟨[], .nil _ _, h.symm⟩
    · simp [partitions, hz] at h
  | succ fuel ih =>
    by_cases hz : left = 0
    · subst left
      simp [partitions] at h
      exact ⟨[], .nil _ _, h.symm⟩
    · simp only [partitions, beq_iff_eq, hz, ite_false, List.mem_flatMap] at h
      obtain ⟨x, hx, hq⟩ := h
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨xs, hv, he⟩ := ih hq
      refine ⟨(i+1)::xs, .cons (by omega) (by omega) (by omega) hv, ?_⟩
      simpa only [List.foldl_cons] using he

theorem validParts_sum {fuel left cap : Nat} {xs : List Nat}
    (h : ValidParts fuel left cap xs) : xs.sum = left := by
  induction h with
  | nil => rfl
  | cons _ hle _ _ ih =>
    simp only [List.sum_cons]
    omega

theorem validParts_of {xs : List Nat} {fuel left cap : Nat}
    (hpos : ∀ x ∈ xs, 0 < x) (hcap : ∀ x ∈ xs, x ≤ cap)
    (hdec : xs.Pairwise (fun a b => b ≤ a))
    (hsum : xs.sum = left) (hf : xs.length ≤ fuel) :
    ValidParts fuel left cap xs := by
  induction xs generalizing fuel left cap with
  | nil =>
    simp at hsum
    exact hsum ▸ ValidParts.nil fuel cap
  | cons x xs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.forall_mem_cons] at hpos hcap
      rw [List.pairwise_cons] at hdec
      simp only [List.sum_cons] at hsum
      have hle : x ≤ left := by omega
      exact .cons hpos.1 hle hcap.1 (ih hpos.2 hdec.1 hdec.2 (by omega) (by simpa using hf))

/-- Every ordinary nonincreasing positive partition of n occurs in the
    original executable enumeration. Positivity gives the fuel bound. -/
theorem profiles_complete (n : Nat) (xs : List Nat)
    (hpos : ∀ x ∈ xs, 0 < x) (hcap : ∀ x ∈ xs, x ≤ n)
    (hdec : xs.Pairwise (fun a b => b ≤ a)) (hsum : xs.sum = n)
    (hf : xs.length ≤ n) :
    xs.foldl Profile.add ({} : Profile) ∈ profiles n :=
  validProfiles_mem (validParts_of hpos hcap hdec hsum hf) _

theorem partitions_exact {fuel left cap : Nat} (p q : Profile) :
    q ∈ partitions fuel left cap p ↔
      ∃ xs, ValidParts fuel left cap xs ∧ xs.foldl Profile.add p = q := by
  constructor
  · exact profile_mem_valid
  · rintro ⟨xs, hv, rfl⟩
    exact validProfiles_mem hv p

theorem validParts_properties {fuel left cap : Nat} {xs : List Nat}
    (h : ValidParts fuel left cap xs) :
    xs.sum = left ∧ xs.length ≤ fuel ∧ (∀ x ∈ xs, 0 < x) ∧
      (∀ x ∈ xs, x ≤ cap) ∧ xs.Pairwise (fun a b => b ≤ a) := by
  induction h with
  | nil => simp
  | cons hpos hle hcap _ ih =>
    obtain ⟨hs, hf, hp, hc, hd⟩ := ih
    simp only [List.sum_cons, List.length_cons, List.forall_mem_cons, List.pairwise_cons]
    exact ⟨by omega, by omega, ⟨hpos, hp⟩,
      ⟨hcap, fun y hy => Nat.le_trans (hc y hy) hcap⟩, hc, hd⟩

theorem positive_parts_fuel {xs : List Nat} (hpos : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hpos
    have h := ih hpos.2
    simp only [List.length_cons, List.sum_cons]
    omega

theorem part_le_sum {xs : List Nat} {x : Nat} (hmem : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hmem
  | cons y xs ih =>
    rw [List.mem_cons] at hmem
    simp only [List.sum_cons]
    rcases hmem with rfl | h
    · omega
    · have hh := ih h
      omega

/-- Exact completeness for the usual nonincreasing positive partitions of n;
    no separate bound on the number or size of parts is needed. -/
theorem profiles_exact (n : Nat) (q : Profile) :
    q ∈ profiles n ↔ ∃ xs : List Nat,
      xs.sum = n ∧ (∀ x ∈ xs, 0 < x) ∧ xs.Pairwise (fun a b => b ≤ a) ∧
        xs.foldl Profile.add ({} : Profile) = q := by
  constructor
  · intro h
    obtain ⟨xs, hv, he⟩ := profile_mem_valid h
    obtain ⟨hs, _, hp, _, hd⟩ := validParts_properties hv
    exact ⟨xs, hs, hp, hd, he⟩
  · rintro ⟨xs, hs, hp, hd, rfl⟩
    have hc : ∀ x ∈ xs, x ≤ n := by
      intro x hx
      simpa only [hs] using part_le_sum hx
    have hf : xs.length ≤ n := by simpa only [hs] using positive_parts_fuel hp
    exact profiles_complete n xs hp hc hd hs hf

#print axioms profiles_exact
#print axioms partitions_exact
#print axioms profiles_complete
end StahlPrices
