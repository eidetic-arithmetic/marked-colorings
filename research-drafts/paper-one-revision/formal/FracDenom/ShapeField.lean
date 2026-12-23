/-
Fill the two endpoints from the first scale on and fill
all counts past the given window. An arbitrary pattern of
interior points inside the window remains untouched.
-/
import FracDenom.ShapePairs

open SimpleGraph Finset
namespace FracDenom.Shape
open PairTable

variable {w r L d N n m z : ℕ} {T : Finset (ℕ × ℕ)}

def field (L : ℕ) (T : Finset (ℕ × ℕ)) : Wide.M where
  carrier := {u | u.2 ≤ 3*u.1 ∧ (u.1 = 0 ∨ L < u.1 ∧
    (u.2 = 0 ∨ u.2 = 3*u.1 ∨ u ∈ T ∨ 2*L < u.1))}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ a b
    simp only [Set.mem_ofPred_eq,Prod.mk_add_mk] at *
    by_cases e : i = 0
    · have g : x = 0 := by omega
      simpa [g,e] using b
    by_cases f : j = 0
    · have g : y = 0 := by omega
      simpa [g,f] using a
    exact ⟨by omega,.inr ⟨by omega,.inr (.inr (.inr (by omega)))⟩⟩

theorem field_iff : (m,z) ∈ field L T ↔ z ≤ 3*m ∧
    (m = 0 ∨ L < m ∧ (z = 0 ∨ z = 3*m ∨ (m,z) ∈ T ∨ 2*L < m)) := Iff.rfl

theorem field_box {u : ℕ × ℕ} (a : u ∈ box L) : u ∈ field L T ↔ u ∈ T := by
  obtain ⟨m,z⟩ := u
  obtain ⟨⟨b,c⟩,d,e⟩ := inside.mp a
  rw [field_iff]
  exact ⟨fun g => ((g.2.resolve_left (by omega)).2.resolve_left (by omega) |>.resolve_left (by omega)).resolve_right (by omega),fun f => ⟨by omega,.inr ⟨b,.inr (.inr (.inl f))⟩⟩⟩

theorem field_ne (L : ℕ) (T : Finset (ℕ × ℕ)) : field L T ≠ ⊥ := by
  have h : (L+1,0) ∈ field L T := field_iff.mpr (by omega)
  intro e
  rw [e, AddSubmonoid.mem_bot] at h
  exact (Nat.succ_ne_zero L) (congrArg Prod.fst h)

theorem field_valid (L : ℕ) (T : Finset (ℕ × ℕ)) : Wide.Valid (field L T) :=
  fun _ h => h.1

open Classical in
noncomputable def sample (L : ℕ) (T : Finset (ℕ × ℕ)) :=
  (range (3*L+2) ×ˢ range (9*L+4)).filter fun u => u ∈ field L T

theorem sample_iff {u : ℕ × ℕ} :
    u ∈ sample L T ↔ u ∈ field L T ∧ u.1 ≤ 3*L+1 := by
  classical
  rw [sample,mem_filter,mem_product,mem_range,mem_range]
  constructor
  · exact fun h => ⟨h.2,by omega⟩
  rintro ⟨a,b⟩
  have := field_valid L T u a
  exact ⟨⟨by omega,by omega⟩,a⟩

theorem sample_all (L : ℕ) (T : Finset (ℕ × ℕ)) :
    AddSubmonoid.closure (sample L T : Set (ℕ × ℕ)) = field L T := by
  apply le_antisymm
  · exact AddSubmonoid.closure_le.mpr (fun _ t => (sample_iff.mp t).1)
  rintro ⟨m,z⟩
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
    intro g
    by_cases e : m ≤ 3*L+1
    · exact AddSubmonoid.subset_closure (sample_iff.mpr ⟨g,e⟩)
    have := field_valid L T (m,z) g
    let a := if 3*(L+1) ≤ z then 3*(L+1) else 0
    have q : a = 0 ∨ a = 3*(L+1) := by unfold a; split <;> simp
    have t : z-a ≤ 3*(m-(L+1)) ∧ a ≤ z := by
      unfold a
      split <;> omega
    have h : (L+1,a) ∈ sample L T :=
      sample_iff.mpr ⟨field_iff.mpr (by omega),show L+1 ≤ 3*L+1 by omega⟩
    have v := ih (m-(L+1)) (by omega) (z-a) (field_iff.mpr (by omega))
    have x : (m,z) = (L+1,a) + (m-(L+1),z-a) := Prod.ext
      (show m = L+1+(m-(L+1)) by omega) (show z = a+(z-a) by omega)
    rw [x]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure h) v

end FracDenom.Shape
