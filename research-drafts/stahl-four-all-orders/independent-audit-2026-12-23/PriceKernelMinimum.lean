import PriceKernelBase
import PriceKernelPartitions
namespace StahlPrices

theorem foldMin_le_element (xs : List Nat) (a x : Nat) (hx : x ∈ xs) :
    xs.foldl min a ≤ x := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | h
    · exact Nat.le_trans (foldMin_le_seed ys (min a x)) (Nat.min_le_right a x)
    · exact ih (min a y) h

theorem foldMin_ge_iff (xs : List Nat) (a k : Nat) :
    k ≤ xs.foldl min a ↔ k ≤ a ∧ ∀ x ∈ xs, k ≤ x := by
  constructor
  · intro h
    exact ⟨Nat.le_trans h (foldMin_le_seed xs a),
      fun x hx => Nat.le_trans h (foldMin_le_element xs a x hx)⟩
  · rintro ⟨hseed, h⟩
    induction xs generalizing a with
    | nil => exact hseed
    | cons y ys ih =>
      simp only [List.foldl_cons]
      rw [List.forall_mem_cons] at h
      exact ih (min a y) (Nat.le_min.mpr ⟨hseed,h.1⟩) h.2

def profileValue (price : Nat) (p : Profile) : Nat :=
  100*p.e4 + price*p.edges

theorem floorPrice_le_profile (n price : Nat) (p : Profile)
    (hp : p ∈ profiles n) : floorPrice n price ≤ profileValue price p := by
  unfold floorPrice profileValue
  exact foldMin_le_element _ _ _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

/-- Exact lower-bound characterization of the existing numeric functional,
    including its explicit finite seed. -/
theorem floorPrice_ge_iff (n price k : Nat) :
    k ≤ floorPrice n price ↔ k ≤ 100*c4 n ∧
      ∀ p ∈ profiles n, k ≤ profileValue price p := by
  rw [floorPrice, foldMin_ge_iff]
  constructor
  · rintro ⟨hcap,h⟩
    exact ⟨hcap,fun p hp => h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩
  · rintro ⟨hcap,h⟩
    refine ⟨hcap,?_⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact h p hp

/-- Thus a certificate for the executable floor gives a lower bound for
    every ordinary positive nonincreasing partition. -/
theorem floorPrice_le_partition (n price : Nat) (xs : List Nat)
    (hs : xs.sum = n) (hp : ∀ x ∈ xs, 0 < x)
    (hd : xs.Pairwise (fun a b => b ≤ a)) :
    floorPrice n price ≤ profileValue price (xs.foldl Profile.add ({} : Profile)) :=
  floorPrice_le_profile n price _ ((profiles_exact n _).mpr ⟨xs,hs,hp,hd,rfl⟩)

#print axioms floorPrice_ge_iff
#print axioms floorPrice_le_partition
end StahlPrices
