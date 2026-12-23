import GroundReduction

namespace StahlFour

/-- Consecutive four-sets on a nine-cycle, in the order obtained by stepping
    four places around the circle. Consecutive vertices are disjoint. -/
def groundNineMask (i : Fin 9) : Mask 9 :=
  fun j => decide ((j.val + 9 - (4*i.val)%9)%9 < 4)

private theorem groundNineMask_card : ∀ i : Fin 9, (List.finRange 9).countP (groundNineMask i) = 4 := by
  decide

def groundNineVertex (i : Fin 9) : FourSet 9 :=
  ⟨groundNineMask i, groundNineMask_card i⟩

private theorem groundNineAdjacent_disjoint : ∀ i j : Fin 9,
    (groundNineVertex i).val j = true →
    (groundNineVertex (i+1)).val j = false := by decide

def groundNineIndices : List (Fin 9) := [0,1,2,3,4,5,6,7,8]

private def groundBit (b : Bool) : Nat := if b then 1 else 0

private theorem ground_adj_bit_bound (a b : Bool) (h : a = true → b = false) :
    groundBit a + groundBit b ≤ 1 := by
  cases a <;> cases b <;> simp [groundBit] at h ⊢

private theorem ground_nine_bool_bound (f : Fin 9 → Bool)
    (h : ∀ i, f i = true → f (i+1) = false) :
    (groundNineIndices.map (fun i => groundBit (f i))).sum ≤ 4 := by
  have h0 := ground_adj_bit_bound (f 0) (f 1) (h 0)
  have h1 := ground_adj_bit_bound (f 1) (f 2) (h 1)
  have h2 := ground_adj_bit_bound (f 2) (f 3) (h 2)
  have h3 := ground_adj_bit_bound (f 3) (f 4) (h 3)
  have h4 := ground_adj_bit_bound (f 4) (f 5) (h 4)
  have h5 := ground_adj_bit_bound (f 5) (f 6) (h 5)
  have h6 := ground_adj_bit_bound (f 6) (f 7) (h 6)
  have h7 := ground_adj_bit_bound (f 7) (f 8) (h 7)
  have h8 := ground_adj_bit_bound (f 8) (f 0) (h 8)
  simp only [groundNineIndices,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

def groundNineRead (f : Family 9) : Nat :=
  (groundNineIndices.map (fun i => groundBit (f (groundNineVertex i)))).sum

theorem groundNineRead_bound (f : Family 9) (h : Intersecting f) :
    groundNineRead f ≤ 4 := by
  apply ground_nine_bool_bound (fun i => f (groundNineVertex i))
  intro i hi
  cases hb : f (groundNineVertex (i+1))
  · rfl
  · obtain ⟨j,hj,hk⟩ := h (groundNineVertex i) (groundNineVertex (i+1)) hi hb
    rw [groundNineAdjacent_disjoint i j hj] at hk
    contradiction

private theorem ground_nine_sum_eq (fs : List (Family 9)) :
    (groundNineIndices.map (fun i => incidence fs (groundNineVertex i))).sum =
      (fs.map groundNineRead).sum := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    change (groundNineIndices.map (fun i => incidence (f::fs) (groundNineVertex i))).sum =
      groundNineRead f + (fs.map groundNineRead).sum
    have he : (fun i => incidence (f::fs) (groundNineVertex i)) =
      (fun i => incidence fs (groundNineVertex i) + groundBit (f (groundNineVertex i))) := by
      funext i
      simp only [incidence,List.countP_cons,groundBit]
    rw [he,sum_map_add,ih]
    unfold groundNineRead
    omega

private theorem ground_sum_bounds (xs : List α) (g : α → Nat) (a b : Nat)
    (ha : ∀ i ∈ xs, a ≤ g i) (hb : ∀ i ∈ xs, g i ≤ b) :
    a*xs.length ≤ (xs.map g).sum ∧ (xs.map g).sum ≤ b*xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hb j (by simp [hj]))
    have ha' := ha i (by simp)
    have hb' := hb i (by simp)
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

/-- Unconditional lower bound on an actual 9-cycle of disjoint four-sets;
    multiplying by four and integrality gives exactly 9q−6. -/
theorem ground_nine_lower : LastResidueLower 9 := by
  intro q hq fs hf
  have ha : ∀ i ∈ groundNineIndices, 4*q-3 ≤ incidence fs (groundNineVertex i) := by
    intro i hi
    have hh := hf.2 (groundNineVertex i)
    rw [marked_const] at hh
    simpa using hh
  have hb : ∀ i ∈ groundNineIndices, incidence fs (groundNineVertex i) ≤ fs.length := by
    intro i hi
    exact List.countP_le_length
  have H := (ground_sum_bounds groundNineIndices (fun i => incidence fs (groundNineVertex i))
    (4*q-3) fs.length ha hb).1
  have hlen : groundNineIndices.length = 9 := by decide
  rw [hlen,ground_nine_sum_eq] at H
  have K := (ground_sum_bounds fs groundNineRead 0 4
    (fun _ _ => Nat.zero_le _) (fun f hm => groundNineRead_bound f (hf.1 f hm))).2
  omega

#print axioms groundNineRead_bound
#print axioms ground_nine_lower

end StahlFour
