import CNFMoreCases
namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP StahlOneMark

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def n11_e1_exception_inside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 4, 5, 6]]
  exception := some 85
  i := 0
  j := 295
  u := 2
  v := 1
  s := ⟨mask [0, 1, 2, 3], by decide⟩
  t := ⟨mask [4, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_exception_inside_cover (proof : List Step)
    (hr : checkProof n11_e1_exception_inside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_exception_inside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_exception_inside proof hr fs hlen hc hd

#print axioms no_n11_e1_exception_inside_cover

def n11_e1_exception_outside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2, 4, 5]]
  exception := some 127
  i := 0
  j := 295
  u := 2
  v := 1
  s := ⟨mask [0, 1, 2, 3], by decide⟩
  t := ⟨mask [4, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_exception_outside_cover (proof : List Step)
    (hr : checkProof n11_e1_exception_outside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_exception_outside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_exception_outside proof hr fs hlen hc hd

#print axioms no_n11_e1_exception_outside_cover

def n11_e1_pair_core_inside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1]]
  exception := none
  i := 36
  j := 184
  u := 2
  v := 1
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_core_inside_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_core_inside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_core_inside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_core_inside proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_core_inside_cover

def n11_e1_pair_core_outside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2]]
  exception := none
  i := 8
  j := 240
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_core_outside_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_core_outside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_core_outside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_core_outside proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_core_outside_cover

def n11_e1_pair_hole_inside_00 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [2, 3, 4, 5]]
  exception := none
  i := 36
  j := 184
  u := 2
  v := 1
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_inside_00_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_inside_00.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_inside_00.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_inside_00 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_inside_00_cover

def n11_e1_pair_hole_inside_01 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [1, 2, 3, 4]]
  exception := none
  i := 36
  j := 184
  u := 2
  v := 1
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_inside_01_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_inside_01.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_inside_01.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_inside_01 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_inside_01_cover

def n11_e1_pair_hole_inside_10 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [0, 2, 3, 4]]
  exception := none
  i := 37
  j := 174
  u := 2
  v := 1
  s := ⟨mask [0, 2, 3, 5], by decide⟩
  t := ⟨mask [1, 4, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_inside_10_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_inside_10.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_inside_10.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_inside_10 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_inside_10_cover

def n11_e1_pair_hole_inside_11 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [0, 1, 2, 3]]
  exception := none
  i := 36
  j := 184
  u := 2
  v := 1
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_inside_11_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_inside_11.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_inside_11.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_inside_11 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_inside_11_cover

def n11_e1_pair_hole_outside_00 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [3, 4, 5, 6]]
  exception := none
  i := 8
  j := 240
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_outside_00_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_outside_00.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_outside_00.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_outside_00 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_outside_00_cover

def n11_e1_pair_hole_outside_01 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [1, 3, 4, 5]]
  exception := none
  i := 8
  j := 240
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_outside_01_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_outside_01.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_outside_01.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_outside_01 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_outside_01_cover

def n11_e1_pair_hole_outside_10 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [0, 3, 4, 5]]
  exception := none
  i := 8
  j := 240
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_outside_10_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_outside_10.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_outside_10.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_outside_10 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_outside_10_cover

def n11_e1_pair_hole_outside_11 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [0, 1, 3, 4]]
  exception := none
  i := 9
  j := 230
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 5], by decide⟩
  t := ⟨mask [2, 4, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_outside_11_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_outside_11.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_outside_11.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_outside_11 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_outside_11_cover

def n11_e1_pair_hole_outside_12 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [0, 1, 2, 3]]
  exception := none
  i := 8
  j := 240
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_pair_hole_outside_12_cover (proof : List Step)
    (hr : checkProof n11_e1_pair_hole_outside_12.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_pair_hole_outside_12.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_pair_hole_outside_12 proof hr fs hlen hc hd

#print axioms no_n11_e1_pair_hole_outside_12_cover

def n11_e1_two_pair_loss_disjoint_inside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [2, 3]]
  exception := none
  i := 43
  j := 159
  u := 2
  v := 1
  s := ⟨mask [0, 2, 4, 5], by decide⟩
  t := ⟨mask [1, 3, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_two_pair_loss_disjoint_inside_cover (proof : List Step)
    (hr : checkProof n11_e1_two_pair_loss_disjoint_inside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_two_pair_loss_disjoint_inside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_two_pair_loss_disjoint_inside proof hr fs hlen hc hd

#print axioms no_n11_e1_two_pair_loss_disjoint_inside_cover

def n11_e1_two_pair_loss_disjoint_outside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [3, 4]]
  exception := none
  i := 9
  j := 230
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 5], by decide⟩
  t := ⟨mask [2, 4, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_two_pair_loss_disjoint_outside_cover (proof : List Step)
    (hr : checkProof n11_e1_two_pair_loss_disjoint_outside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_two_pair_loss_disjoint_outside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_two_pair_loss_disjoint_outside proof hr fs hlen hc hd

#print axioms no_n11_e1_two_pair_loss_disjoint_outside_cover

def n11_e1_two_pair_loss_equal_inside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [0, 1]]
  exception := none
  i := 36
  j := 184
  u := 2
  v := 1
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_two_pair_loss_equal_inside_cover (proof : List Step)
    (hr : checkProof n11_e1_two_pair_loss_equal_inside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_two_pair_loss_equal_inside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_two_pair_loss_equal_inside proof hr fs hlen hc hd

#print axioms no_n11_e1_two_pair_loss_equal_inside_cover

def n11_e1_two_pair_loss_equal_outside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [1, 2]]
  exception := none
  i := 8
  j := 240
  u := 2
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_two_pair_loss_equal_outside_cover (proof : List Step)
    (hr : checkProof n11_e1_two_pair_loss_equal_outside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_two_pair_loss_equal_outside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_two_pair_loss_equal_outside proof hr fs hlen hc hd

#print axioms no_n11_e1_two_pair_loss_equal_outside_cover

def n11_e1_two_pair_loss_overlap_center : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [0, 2]]
  exception := none
  i := 64
  j := 138
  u := 2
  v := 1
  s := ⟨mask [0, 3, 4, 5], by decide⟩
  t := ⟨mask [1, 2, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_two_pair_loss_overlap_center_cover (proof : List Step)
    (hr : checkProof n11_e1_two_pair_loss_overlap_center.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_two_pair_loss_overlap_center.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_two_pair_loss_overlap_center proof hr fs hlen hc hd

#print axioms no_n11_e1_two_pair_loss_overlap_center_cover

def n11_e1_two_pair_loss_overlap_leaf : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[0, 1], [1, 2]]
  exception := none
  i := 36
  j := 184
  u := 2
  v := 1
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_two_pair_loss_overlap_leaf_cover (proof : List Step)
    (hr : checkProof n11_e1_two_pair_loss_overlap_leaf.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_two_pair_loss_overlap_leaf.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_two_pair_loss_overlap_leaf proof hr fs hlen hc hd

#print axioms no_n11_e1_two_pair_loss_overlap_leaf_cover

def n11_e1_two_pair_loss_overlap_outside : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := [[1, 2], [1, 3]]
  exception := none
  i := 15
  j := 215
  u := 2
  v := 1
  s := ⟨mask [0, 1, 4, 5], by decide⟩
  t := ⟨mask [2, 3, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_two_pair_loss_overlap_outside_cover (proof : List Step)
    (hr : checkProof n11_e1_two_pair_loss_overlap_outside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1_two_pair_loss_overlap_outside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1_two_pair_loss_overlap_outside proof hr fs hlen hc hd

#print axioms no_n11_e1_two_pair_loss_overlap_outside_cover

def n11_e1 : CanonicalCase where
  b := 5
  positive_b := by decide
  marks := [(0, 1)]
  losses := []
  exception := none
  i := 0
  j := 295
  u := 2
  v := 1
  s := ⟨mask [0, 1, 2, 3], by decide⟩
  t := ⟨mask [4, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e1_cover (proof : List Step)
    (hr : checkProof n11_e1.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e1.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e1 proof hr fs hlen hc hd

#print axioms no_n11_e1_cover

def n11_e2_pair_loss_double_inside : CanonicalCase where
  b := 6
  positive_b := by decide
  marks := [(0, 2)]
  losses := [[0, 1]]
  exception := none
  i := 36
  j := 184
  u := 3
  v := 1
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e2_pair_loss_double_inside_cover (proof : List Step)
    (hr : checkProof n11_e2_pair_loss_double_inside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 6)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e2_pair_loss_double_inside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e2_pair_loss_double_inside proof hr fs hlen hc hd

#print axioms no_n11_e2_pair_loss_double_inside_cover

def n11_e2_pair_loss_double_outside : CanonicalCase where
  b := 6
  positive_b := by decide
  marks := [(0, 2)]
  losses := [[1, 2]]
  exception := none
  i := 8
  j := 240
  u := 3
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e2_pair_loss_double_outside_cover (proof : List Step)
    (hr : checkProof n11_e2_pair_loss_double_outside.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 6)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e2_pair_loss_double_outside.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e2_pair_loss_double_outside proof hr fs hlen hc hd

#print axioms no_n11_e2_pair_loss_double_outside_cover

def n11_e2_pair_loss_split_both : CanonicalCase where
  b := 6
  positive_b := by decide
  marks := [(0, 1), (1, 1)]
  losses := [[0, 1]]
  exception := none
  i := 36
  j := 184
  u := 2
  v := 2
  s := ⟨mask [0, 2, 3, 4], by decide⟩
  t := ⟨mask [1, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e2_pair_loss_split_both_cover (proof : List Step)
    (hr : checkProof n11_e2_pair_loss_split_both.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 6)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e2_pair_loss_split_both.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e2_pair_loss_split_both proof hr fs hlen hc hd

#print axioms no_n11_e2_pair_loss_split_both_cover

def n11_e2_pair_loss_split_neither : CanonicalCase where
  b := 6
  positive_b := by decide
  marks := [(0, 1), (1, 1)]
  losses := [[2, 3]]
  exception := none
  i := 1
  j := 275
  u := 3
  v := 1
  s := ⟨mask [0, 1, 2, 4], by decide⟩
  t := ⟨mask [3, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e2_pair_loss_split_neither_cover (proof : List Step)
    (hr : checkProof n11_e2_pair_loss_split_neither.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 6)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e2_pair_loss_split_neither.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e2_pair_loss_split_neither proof hr fs hlen hc hd

#print axioms no_n11_e2_pair_loss_split_neither_cover

def n11_e2_pair_loss_split_one : CanonicalCase where
  b := 6
  positive_b := by decide
  marks := [(0, 1), (1, 1)]
  losses := [[0, 2]]
  exception := none
  i := 8
  j := 240
  u := 3
  v := 1
  s := ⟨mask [0, 1, 3, 4], by decide⟩
  t := ⟨mask [2, 5, 6, 7], by decide⟩
  hi := by rfl
  hj := by rfl
  hs := by decide
  ht := by decide
  dis := isDisjoint_sound _ _ (by decide)

theorem no_n11_e2_pair_loss_split_one_cover (proof : List Step)
    (hr : checkProof n11_e2_pair_loss_split_one.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 6)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, n11_e2_pair_loss_split_one.dem s ≤ incidence fs s) : False :=
  no_canonical_cover n11_e2_pair_loss_split_one proof hr fs hlen hc hd

#print axioms no_n11_e2_pair_loss_split_one_cover

def allCases : List (String × CanonicalCase) := [
  ("n11-e1-exception-inside", n11_e1_exception_inside),
  ("n11-e1-exception-outside", n11_e1_exception_outside),
  ("n11-e1-pair-core-inside", n11_e1_pair_core_inside),
  ("n11-e1-pair-core-outside", n11_e1_pair_core_outside),
  ("n11-e1-pair-hole-inside-00", n11_e1_pair_hole_inside_00),
  ("n11-e1-pair-hole-inside-01", n11_e1_pair_hole_inside_01),
  ("n11-e1-pair-hole-inside-10", n11_e1_pair_hole_inside_10),
  ("n11-e1-pair-hole-inside-11", n11_e1_pair_hole_inside_11),
  ("n11-e1-pair-hole-outside-00", n11_e1_pair_hole_outside_00),
  ("n11-e1-pair-hole-outside-01", n11_e1_pair_hole_outside_01),
  ("n11-e1-pair-hole-outside-10", n11_e1_pair_hole_outside_10),
  ("n11-e1-pair-hole-outside-11", n11_e1_pair_hole_outside_11),
  ("n11-e1-pair-hole-outside-12", n11_e1_pair_hole_outside_12),
  ("n11-e1-two-pair-loss-disjoint-inside", n11_e1_two_pair_loss_disjoint_inside),
  ("n11-e1-two-pair-loss-disjoint-outside", n11_e1_two_pair_loss_disjoint_outside),
  ("n11-e1-two-pair-loss-equal-inside", n11_e1_two_pair_loss_equal_inside),
  ("n11-e1-two-pair-loss-equal-outside", n11_e1_two_pair_loss_equal_outside),
  ("n11-e1-two-pair-loss-overlap-center", n11_e1_two_pair_loss_overlap_center),
  ("n11-e1-two-pair-loss-overlap-leaf", n11_e1_two_pair_loss_overlap_leaf),
  ("n11-e1-two-pair-loss-overlap-outside", n11_e1_two_pair_loss_overlap_outside),
  ("n11-e1", n11_e1),
  ("n11-e2-pair-loss-double-inside", n11_e2_pair_loss_double_inside),
  ("n11-e2-pair-loss-double-outside", n11_e2_pair_loss_double_outside),
  ("n11-e2-pair-loss-split-both", n11_e2_pair_loss_split_both),
  ("n11-e2-pair-loss-split-neither", n11_e2_pair_loss_split_neither),
  ("n11-e2-pair-loss-split-one", n11_e2_pair_loss_split_one)
]

end StahlCNFMore
