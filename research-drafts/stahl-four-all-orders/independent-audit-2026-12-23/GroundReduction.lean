import StarSeparation

namespace StahlFour

/-- Increasing enumeration of the complement of one point. -/
def groundSkip (x : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  ⟨if i.val < x.val then i.val else i.val+1, by split <;> omega⟩

theorem groundSkip_ne (x : Fin (n+1)) (i : Fin n) : groundSkip x i ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  change (if i.val < x.val then i.val else i.val+1) = x.val at hv
  split at hv <;> omega

/-- Inverse on unequal points; no arbitrary preimage choice. -/
def groundUnskip (x j : Fin (n+1)) (h : j ≠ x) : Fin n :=
  ⟨if j.val < x.val then j.val else j.val-1, by
    have hne : j.val ≠ x.val := fun H => h (Fin.eq_of_val_eq H)
    split <;> omega⟩

theorem groundSkip_unskip (x j : Fin (n+1)) (h : j ≠ x) :
    groundSkip x (groundUnskip x j h) = j := by
  apply Fin.eq_of_val_eq
  have hne : j.val ≠ x.val := fun H => h (Fin.eq_of_val_eq H)
  change (if (if j.val < x.val then j.val else j.val-1) < x.val
    then (if j.val < x.val then j.val else j.val-1)
    else (if j.val < x.val then j.val else j.val-1)+1) = j.val
  by_cases hc : j.val < x.val
  · simp [hc]
  · have hn : ¬ j.val-1 < x.val := by omega
    simp [hc, hn]
    omega

theorem groundUnskip_skip (x : Fin (n+1)) (i : Fin n) :
    groundUnskip x (groundSkip x i) (groundSkip_ne x i) = i := by
  apply Fin.eq_of_val_eq
  change (if (if i.val < x.val then i.val else i.val+1) < x.val
    then (if i.val < x.val then i.val else i.val+1)
    else (if i.val < x.val then i.val else i.val+1)-1) = i.val
  by_cases hc : i.val < x.val
  · simp [hc]
  · have hn : ¬ i.val+1 < x.val := by omega
    simp [hc,hn]

theorem groundSkip_inj (x : Fin (n+1)) (i j : Fin n)
    (h : groundSkip x i = groundSkip x j) : i = j := by
  apply Fin.eq_of_val_eq
  have hv := congrArg Fin.val h
  change (if i.val < x.val then i.val else i.val+1) =
    (if j.val < x.val then j.val else j.val+1) at hv
  split at hv <;> split at hv <;> omega

theorem ground_finRange_perm (x : Fin (n+1)) :
    List.Perm (List.finRange (n+1)) ((List.finRange n).map (groundSkip x) ++ [x]) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).2
  · intro j
    constructor
    · intro _
      by_cases h : j = x
      · simp [h]
      · apply List.mem_append.mpr
        exact Or.inl (List.mem_map.mpr ⟨groundUnskip x j h, List.mem_finRange _, groundSkip_unskip x j h⟩)
    · intro _
      exact List.mem_finRange j
  · rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · change List.Pairwise (fun a b => a ≠ b) (List.map _ _)
      rw [List.pairwise_map]
      exact (List.nodup_finRange n).imp (fun h he => h (groundSkip_inj x _ _ he))
    · intro a ha b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      simp at hb
      subst b
      exact groundSkip_ne x i

def groundLiftMask (x : Fin (n+1)) (s : Mask n) : Mask (n+1) :=
  fun j => if h : j = x then false else s (groundUnskip x j h)

@[simp] theorem groundLiftMask_deleted (x : Fin (n+1)) (s : Mask n) :
    groundLiftMask x s x = false := by simp [groundLiftMask]

@[simp] theorem groundLiftMask_skip (x : Fin (n+1)) (s : Mask n) (i : Fin n) :
    groundLiftMask x s (groundSkip x i) = s i := by
  simp [groundLiftMask,groundSkip_ne,groundUnskip_skip]

/-- Lift along the ground injection; the actual four-subset condition is retained. -/
def groundLift (x : Fin (n+1)) (s : FourSet n) : FourSet (n+1) :=
  ⟨groundLiftMask x s.val, by
    rw [(ground_finRange_perm x).countP_eq (groundLiftMask x s.val),
      List.countP_append,List.countP_map,List.countP_singleton]
    simp [Function.comp_def,s.property]⟩

@[simp] theorem groundLift_at_deleted (x : Fin (n+1)) (s : FourSet n) :
    (groundLift x s).val x = false := groundLiftMask_deleted x s.val

@[simp] theorem groundLift_at_skip (x : Fin (n+1)) (s : FourSet n) (i : Fin n) :
    (groundLift x s).val (groundSkip x i) = s.val i := groundLiftMask_skip x s.val i

def groundRestrict (x : Fin (n+1)) (f : Family (n+1)) : Family n :=
  fun s => f (groundLift x s)

theorem ground_restrict_intersecting (x : Fin (n+1)) (f : Family (n+1))
    (hf : Intersecting f) : Intersecting (groundRestrict x f) := by
  intro s t hs ht
  obtain ⟨j,hj,hk⟩ := hf (groundLift x s) (groundLift x t) hs ht
  have hne : j ≠ x := by
    intro he; subst j; simp at hj
  refine ⟨groundUnskip x j hne, ?_, ?_⟩
  · rw [← groundLift_at_skip x s (groundUnskip x j hne),groundSkip_unskip]
    exact hj
  · rw [← groundLift_at_skip x t (groundUnskip x j hne),groundSkip_unskip]
    exact hk

theorem ground_restrict_incidence (x : Fin (n+1)) (fs : List (Family (n+1))) (s : FourSet n) :
    incidence (fs.map (groundRestrict x)) s = incidence fs (groundLift x s) := by
  simp [incidence, List.countP_map, Function.comp_def, groundRestrict]

theorem ground_restrict_cover (x : Fin (n+1)) (fs : List (Family (n+1))) (base : Nat)
    (h : Covers fs base (fun _ => 0)) :
    Covers (fs.map (groundRestrict x)) base (fun _ => 0) := by
  constructor
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact ground_restrict_intersecting x g (h.1 g hg)
  · intro s
    rw [ground_restrict_incidence,marked_const]
    have hh := h.2 (groundLift x s)
    rw [marked_const] at hh
    simpa using hh

/-- Remove every copy of the full star centered at x before restriction. -/
def groundZeroAt (a : Fin m → Nat) (x : Fin m) : Fin m → Nat :=
  fun j => if j = x then 0 else a j

theorem ground_zero_weight (a : Fin m → Nat) (x : Fin m) :
    weight (groundZeroAt a x) + a x = weight a := by
  let w : Fin m → Nat := fun i => if i = x then a x else 0
  have hsum : (fun i => groundZeroAt a x i + w i) = a := by
    funext i
    by_cases h : i = x
    · subst i; simp [groundZeroAt,w]
    · simp [groundZeroAt,w,h]
  have hw : weight w = a x := by
    unfold weight w
    rw [sum_single,(List.nodup_finRange m).count_of_mem (List.mem_finRange x)]
    simp
  have he := weight_add (groundZeroAt a x) w
  rw [hsum,hw] at he
  exact he.symm

theorem ground_zero_marked (x : Fin (n+1)) (a : Fin (n+1) → Nat) (s : FourSet n) :
    marked (groundZeroAt a x) (groundLift x s) = marked a (groundLift x s) := by
  unfold marked
  congr 1
  apply List.map_congr_left
  intro i hi
  by_cases h : i = x
  · subst i; simp
  · simp [groundZeroAt,h]

theorem ground_delete_center (x : Fin (n+1)) (a : Fin (n+1) → Nat)
    (rest : List (Family (n+1))) (base : Nat)
    (h : Covers (stars a ++ rest) base (fun _ => 0)) :
    ∃ fs : List (Family n), Covers fs base (fun _ => 0) ∧
      fs.length + a x = (stars a ++ rest).length := by
  let d := groundZeroAt a x
  let fs := (stars d ++ rest).map (groundRestrict x)
  have happ (c : Fin (n+1) → Nat) (s : FourSet (n+1)) :
      incidence (stars c ++ rest) s = marked c s + incidence rest s := by
    unfold incidence
    rw [List.countP_append]
    exact congrArg (fun k => k+incidence rest s)
      (incidence_starsFrom (List.finRange (n+1)) c s)
  refine ⟨fs, ?_, ?_⟩
  · constructor
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      rcases List.mem_append.mp hg with hg | hg
      · exact ground_restrict_intersecting x g (starsFrom_intersecting _ _ _ hg)
      · exact ground_restrict_intersecting x g (h.1 g (List.mem_append.mpr (Or.inr hg)))
    · intro s
      change base + marked (fun _ => 0) s ≤ incidence
        ((stars d ++ rest).map (groundRestrict x)) s
      rw [ground_restrict_incidence,happ,ground_zero_marked]
      have he := h.2 (groundLift x s)
      rw [happ,marked_const] at he
      rw [marked_const]
      simpa using he
  · change ((stars d ++ rest).map (groundRestrict x)).length + a x =
      (stars a ++ rest).length
    simp only [List.length_map,List.length_append,stars,length_starsFrom]
    have hh := ground_zero_weight a x
    change weight d + a x = weight a at hh
    change weight d + rest.length + a x = weight a + rest.length
    omega

/-- At a least failing ground size, every actual full-star count is < q. -/
theorem ground_bound_centers (n q : Nat) (hn : 8 ≤ n) (hq : 1 ≤ q)
    (a : Fin (n+1) → Nat) (rest : List (Family (n+1)))
    (h : Covers (stars a ++ rest) (4*q-3) (fun _ => 0))
    (hlen : (stars a ++ rest).length = q*(n+1)-7)
    (hsmaller : UniformLower n (4*q-3) (q*n-6)) :
    ∀ x, a x ≤ q-1 := by
  intro x
  obtain ⟨fs,hfs,hflen⟩ := ground_delete_center x a rest _ h
  have hl := hsmaller fs hfs
  have hmul : 8 ≤ q*n := by
    calc
      8 ≤ n := hn
      _ = 1*n := by simp
      _ ≤ q*n := Nat.mul_le_mul_right n hq
  rw [hlen,Nat.mul_succ] at hflen
  omega

def EmptyFamily (n : Nat) : Family n := fun _ => false

theorem emptyFamily_intersecting (n : Nat) : Intersecting (EmptyFamily n) := by
  intro s t h
  simp [EmptyFamily] at h

/-- Pad an arbitrary strict counterexample to exactly the target price minus one. -/
theorem ground_pad_cover (fs : List (Family n)) (base k : Nat)
    (h : Covers fs base (fun _ => 0)) (hlen : fs.length ≤ k) :
    ∃ gs : List (Family n), Covers gs base (fun _ => 0) ∧ gs.length = k := by
  refine ⟨fs ++ List.replicate (k-fs.length) (EmptyFamily n), ?_, ?_⟩
  · constructor
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact h.1 f hf
      · rw [(List.mem_replicate.mp hf).2]
        exact emptyFamily_intersecting n
    · intro s
      have hs := h.2 s
      simp [incidence,List.countP_append,List.countP_replicate,EmptyFamily] at hs ⊢
      exact hs
  · simp; omega

/-- The entire normalization into a true marked nonstar residual, using
    explicit smaller-order and smaller-fold lower bounds. -/
theorem ground_normalize_failure (n q : Nat) (hn : 8 ≤ n) (hq : 2 ≤ q)
    (hsmaller : UniformLower n (4*q-3) (q*n-6))
    (hfold : UniformLower (n+1) (4*(q-1)-3) ((q-1)*(n+1)-6))
    (fs : List (Family (n+1))) (hfs : Covers fs (4*q-3) (fun _ => 0))
    (hbad : fs.length < q*(n+1)-6) :
    ∃ (e : Fin (n+1) → Nat) (rest : List (Family (n+1))),
      (∀ g ∈ rest, Nonstar g ∧ Intersecting g) ∧
      Covers rest 1 e ∧ rest.length = n+1+weight e-7 ∧
      (∀ i, e i ≤ q-1) ∧ (∃ i, e i = q-1) := by
  obtain ⟨gs,hgs,hgl⟩ := ground_pad_cover fs _ (q*(n+1)-7) hfs (by omega)
  obtain ⟨a,rest,hr,hlen,hsep⟩ := separated_cover gs _ hgs
  rw [hgl] at hlen
  have ha := ground_bound_centers n q hn (by omega) a rest hsep hlen hsmaller
  have hzero : ∃ i, a i = 0 := by
    by_cases h : ∃ i, a i = 0
    · exact h
    · exfalso
      have hpos : ∀ i, 1 ≤ a i := by
        intro i
        have hne : a i ≠ 0 := fun H => h ⟨i,H⟩
        omega
      obtain ⟨hh,hl⟩ := remove_one_each_star (n+1) q (by omega) hq a hpos rest hsep hlen
      have H := hfold _ hh
      rw [hl] at H
      have hmul : 8 ≤ (q-1)*(n+1) := by
        calc
          8 ≤ n+1 := by omega
          _ = 1*(n+1) := by simp
          _ ≤ (q-1)*(n+1) := Nat.mul_le_mul_right (n+1) (by omega)
      omega
  obtain ⟨hc,hl⟩ := residual_of_separated_stars (n+1) q (by omega) (by omega) a ha rest hsep hlen
  refine ⟨fun i => q-1-a i,rest,hr,hc,hl,?_,?_⟩
  · intro i; exact Nat.sub_le _ _
  · obtain ⟨i,hi⟩ := hzero
    exact ⟨i,by simp [hi]⟩

/-- Two disjoint vertices can use disjoint subpalettes only. -/
theorem ground_pair_incidence_bound (s t : FourSet n) (hsplit : ∀ i, s.val i = true → t.val i = false)
    (fs : List (Family n)) (hf : ∀ g ∈ fs, Intersecting g) :
    incidence fs s + incidence fs t ≤ fs.length := by
  induction fs with
  | nil => simp [incidence]
  | cons g gs ih =>
    have hrest := ih (fun f hf' => hf f (by simp [hf']))
    have hboth : ¬ (g s = true ∧ g t = true) := by
      intro he
      obtain ⟨i,hs,ht⟩ := hf g (by simp) s t he.1 he.2
      rw [hsplit i hs] at ht
      contradiction
    unfold incidence at hrest ⊢
    simp only [List.countP_cons,List.length_cons]
    cases hs : g s <;> cases ht : g t <;> simp [hs,ht] at hboth ⊢ <;> omega

def groundLeftEight : FourSet 8 :=
  ⟨fun i => decide (i.val < 4), by decide⟩

def groundRightEight : FourSet 8 :=
  ⟨fun i => decide (4 ≤ i.val), by decide⟩

theorem ground_eight_lower : LastResidueLower 8 := by
  intro q hq fs hf
  have hdisj : ∀ i, groundLeftEight.val i = true → groundRightEight.val i = false := by decide
  have hb := ground_pair_incidence_bound _ _ hdisj fs hf.1
  have ha := hf.2 groundLeftEight
  have hc := hf.2 groundRightEight
  rw [marked_const] at ha hc
  omega

/-- Explicit proof assembly: the only inputs beyond the already checked
    ground-size normalization are ordinary Kneser lower bounds and true
    nonstar-residual exclusion. No input is an assumed headline theorem. -/
theorem ground_all_last_residue_of_exclusion
    (hOrdinary : ∀ n : Nat, 9 ≤ n → UniformLower n 1 (n-6))
    (hExclude : ∀ (n q : Nat), 9 ≤ n → 2 ≤ q →
      ∀ (e : Fin n → Nat) (rest : List (Family n)),
      (∀ g ∈ rest, Nonstar g ∧ Intersecting g) →
      Covers rest 1 e → rest.length = n+weight e-7 →
      (∀ i, e i ≤ q-1) → (∃ i, e i = q-1) → False) :
    ∀ n : Nat, 8 ≤ n → LastResidueLower n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h8 : n = 8
    · rw [h8]
      exact ground_eight_lower
    · cases n with
      | zero => omega
      | succ n =>
        have hsmall : LastResidueLower n := ih n (by omega) (by omega)
        intro q
        induction q with
        | zero => intro hq; omega
        | succ r ihq =>
          intro hq
          by_cases hr : r = 0
          · subst r
            simpa using hOrdinary (n+1) (by omega)
          · intro fs hfs
            by_cases hb : (r+1)*(n+1)-6 ≤ fs.length
            · exact hb
            · have hf : UniformLower (n+1) (4*((r+1)-1)-3) (((r+1)-1)*(n+1)-6) := by
                have H := ihq (by omega)
                simpa using H
              obtain ⟨e,rest,hrest,hcover,hlen,he,hem⟩ :=
                ground_normalize_failure n (r+1) (by omega) (by omega)
                  (hsmall (r+1) hq) hf fs hfs (by omega)
              exact False.elim (hExclude (n+1) (r+1) (by omega) (by omega)
                e rest hrest hcover hlen he hem)

#print axioms groundSkip_ne
#print axioms groundSkip_unskip
#print axioms groundUnskip_skip
#print axioms ground_finRange_perm
#print axioms ground_restrict_intersecting
#print axioms ground_restrict_cover
#print axioms ground_delete_center
#print axioms ground_bound_centers
#print axioms ground_pad_cover
#print axioms ground_normalize_failure
#print axioms ground_pair_incidence_bound
#print axioms ground_eight_lower
#print axioms ground_all_last_residue_of_exclusion

end StahlFour
