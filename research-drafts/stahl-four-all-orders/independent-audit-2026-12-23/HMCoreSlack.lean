import HMCoreNumeric
import HMCoreNonHM

namespace StahlStructure
open StahlFour

def hmMaximum (n : Nat) : Nat := binom (n-1) 3 + 1 - binom (n-5) 3
def hkGap (n : Nat) : Nat := binom (n-6) 2 - 1

/-- Exact numerical statement of the Han–Kohayakawa refinement used
    in structural.tex, on the actual finite family representation.
    This classical theorem is an explicit interface, not an axiom. -/
def HanKohayakawaBound (n : Nat) : Prop :=
  ∀ f : Family n, Intersecting f →
    (∀ i, ¬ IsStar f i) → ¬ HMContained f →
      familyCard f + hkGap n ≤ hmMaximum n

theorem hm_family_upper (f : Family n) (h : HMContained f) :
    familyCard f ≤ hmMaximum n := by
  obtain ⟨x,B,hx,hh⟩ := h
  have h1 := familyCard_mono hh
  have h2 := hm_card_formula x B hx
  unfold hmMaximum
  omega

theorem sum_countP_add (xs : List α) (p : α → Bool) (k : Nat) :
    (xs.map (fun x => if p x then k else 0)).sum = xs.countP p * k :=
  const_sum xs p k

theorem total_incidence (fs : List (Family n)) :
    ((hmVertices n).map (incidence fs)).sum = (fs.map familyCard).sum := by
  induction fs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    have h : incidence ([] : List (Family n)) = (fun _ => 0) := by rfl
    rw [h]
    simpa using (const_sum (hmVertices n) (fun _ => true) 0)
  | cons f fs ih =>
    have h : incidence (f::fs) = fun s => incidence fs s + (if f s then 1 else 0) := by
      funext s; simp [incidence,List.countP_cons]
    rw [h,nat_sum_add,ih,const_sum]
    simp [familyCard,Nat.add_comm]

theorem sum_exchange (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map fun x => f x y).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    symm
    simpa using (const_sum ys (fun _ => true) 0)
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [nat_sum_add,ih]

theorem sum_map_mul_const (xs : List α) (p : α → Nat) (a : Nat) :
    (xs.map (fun x => p x * a)).sum = (xs.map p).sum * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul]

theorem total_marks (e : Fin n → Nat) :
    ((hmVertices n).map (marked e)).sum = weight e * binom (n-1) 3 := by
  unfold marked weight
  have hswap := @sum_exchange (FourSet n) (Fin n) (hmVertices n) (List.finRange n) (fun (s : FourSet n) i => if s.val i then e i else 0)
  rw [hswap]
  have h : (fun i : Fin n => ((hmVertices n).map (fun s => if s.val i then e i else 0)).sum) =
    fun i => e i * binom (n-1) 3 := by
    funext i
    rw [const_sum]
    change familyCard (star i) * e i = e i * binom (n-1) 3
    rw [star_card,Nat.mul_comm]
  rw [h,sum_map_mul_const]

theorem vertices_count (n : Nat) : (hmVertices n).length = binom n 4 := by
  have h := supportCard_eq (fun _ : Fin n => true)
  have he : supportFamily (fun _ : Fin n => true) = fun _ => true := by
    funext s; exact (supported_spec _ _).mpr (by simp)
  rw [he] at h
  simpa [familyCard,List.countP_true,maskSize] using h

theorem sum_pointwise_le (xs : List α) (p q : α → Nat)
    (h : ∀ a ∈ xs, p a ≤ q a) : (xs.map p).sum ≤ (xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem residual_demand_capacity (fs : List (Family n)) (e : Fin n → Nat)
    (hc : Covers fs 1 e) :
    binom n 4 + weight e * binom (n-1) 3 ≤ (fs.map familyCard).sum := by
  have h := sum_pointwise_le (hmVertices n) (fun s => 1+marked e s)
    (incidence fs) (fun s _ => hc.2 s)
  rw [nat_sum_add,total_marks,total_incidence] at h
  have h1 : ((hmVertices n).map (fun _ => 1)).sum = (hmVertices n).length := by
    simpa using const_sum (hmVertices n) (fun _ => true) 1
  rwa [h1,vertices_count] at h

/-- Structural capacity with the exact number of non-HM occurrences;
    only the explicitly named classical HK extremal theorem is an
    additional mathematical premise. -/
theorem residual_slack_HK (n : Nat) (hk : HanKohayakawaBound n)
    (fs : List (Family n)) (e : Fin n → Nat) (hc : Covers fs 1 e)
    (hns : ∀ f ∈ fs, ∀ i, ¬ IsStar f i) :
    binom n 4 + weight e * binom (n-1) 3 + nonHMCount fs * hkGap n ≤
      fs.length * hmMaximum n := by
  have hcap := residual_demand_capacity fs e hc
  have hsum := sum_pointwise_le fs
    (fun f => familyCard f + (if !(hmFlag f) then hkGap n else 0))
    (fun _ => hmMaximum n) (by
      intro f hf
      cases hh : hmFlag f
      · have hn : ¬ HMContained f := by
          intro h; have hu := (hmFlag_true f).mpr h; simp [hh] at hu
        have hk' := hk f (hc.1 f hf) (hns f hf) hn
        simpa [hh] using hk'
      · have hu := hm_family_upper f ((hmFlag_true f).mp hh)
        simpa [hh] using hu)
  rw [nat_sum_add,const_sum] at hsum
  have hconst : (fs.map (fun _ => hmMaximum n)).sum = fs.length * hmMaximum n := by
    simpa using const_sum fs (fun _ => true) (hmMaximum n)
  rw [hconst,List.countP_eq_length_filter] at hsum
  change (fs.map familyCard).sum + nonHMCount fs * hkGap n ≤ _ at hsum
  omega

theorem residual_two_gap_HK (hn : 8 ≤ n) (hk : HanKohayakawaBound n)
    (fs : List (Family n)) (e : Fin n → Nat)
    (hc : Covers fs 1 e) (hns : ∀ f ∈ fs, ∀ i, ¬ IsStar f i)
    (ht : fs.length + 7 = n + weight e) (hsize : fs.length ≤ 35) :
    binom n 4 + weight e * binom (n-1) 3 + 2 * hkGap n ≤
      fs.length * hmMaximum n := by
  have h1 := residual_slack_HK n hk fs e hc hns
  have h2 := at_least_two_nonHM hn fs e hc ht hsize
  have h3 := Nat.mul_le_mul_right (hkGap n) h2
  omega

/-- The manuscript's n=11,E=3 obstruction, derived from actual
    marked covers and explicitly named HK only. -/
theorem no_eleven_three_marks_HK (hk : HanKohayakawaBound 11)
    (fs : List (Family 11)) (e : Fin 11 → Nat)
    (hc : Covers fs 1 e) (hns : ∀ f ∈ fs, ∀ i, ¬ IsStar f i)
    (he : weight e = 3) (hl : fs.length = 7) : False := by
  have h := residual_two_gap_HK (n := 11) (by decide) hk fs e hc hns (by omega) (by omega)
  rw [he,hl] at h
  have hbad : ¬ (binom 11 4 + 3 * binom (11-1) 3 + 2 * hkGap 11 ≤ 7 * hmMaximum 11) := by decide
  exact hbad h

#print axioms total_incidence
#print axioms total_marks
#print axioms vertices_count
#print axioms residual_demand_capacity
#print axioms residual_slack_HK
#print axioms residual_two_gap_HK
#print axioms no_eleven_three_marks_HK
end StahlStructure
