/-
Partial assignments of disjoint groups extend up to the size of the palette.
-/
import FracDenom.DoublingGraph

open Finset
namespace FracDenom.Doubling

open scoped Classical
variable {I Ω : Type} {k : ℕ} {S T : Finset I} {i j : I}
variable {A B : I → Finset Ω} {X : Finset Ω}

structure Groups (S : Finset I) (k : ℕ) (A : I → Finset Ω) : Prop where
  size : ∀ i ∈ S, (A i).card = k
  apart : (S : Set I).PairwiseDisjoint A

theorem Groups.total (p : Groups S k A) : (S.biUnion A).card = S.card*k := by
  rw [card_biUnion p.apart,sum_congr rfl (g:=fun _ => k) p.size,sum_const,smul_eq_mul]

variable [DecidableEq I]

theorem Groups.add (p : Groups S k A) (n : i ∉ S) (s : X.card = k)
    (d : Disjoint X (S.biUnion A)) :
    ∃ B, Groups (insert i S) k B ∧ B i = X ∧ ∀ j ∈ S, B j = A j := by
  let B (j : I) := if j = i then X else A j
  have e (j) (h : j ∈ S) : B j = A j := ite_eq_right (show j ≠ i from fun w => n (w ▸ h))
  have g : B i = X := ite_eq_left rfl
  have x (j) (h : j ∈ S) : Disjoint X (A j) :=
    disjoint_left.mpr fun o u v => disjoint_left.mp d u (mem_biUnion.mpr ⟨j,h,v⟩)
  refine ⟨B,⟨?_,?_⟩,g,e⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|h
    · rw [g,s]
    rw [e _ h,p.size _ h]
  intro a ha b hb w
  change Disjoint (B a) (B b)
  rcases mem_insert.mp ha with rfl|h <;> rcases mem_insert.mp hb with rfl|t
  · exact (w rfl).elim
  · rw [g,e _ t]; exact x _ t
  · rw [g,e _ h]; exact (x _ h).symm
  rw [e _ h,e _ t]; exact p.apart h t w

variable [Fintype I] [Fintype Ω]

theorem Groups.complete (p : Groups S k A) (m : Fintype.card I*k ≤ Fintype.card Ω) :
    ∃ B, Groups univ k B ∧ ∀ j ∈ S, B j = A j := by
  suffices a : ∀ n, ∀ S : Finset I, Fintype.card I ≤ S.card+n →
      ∀ A : I → Finset Ω, Groups S k A → ∃ B, Groups univ k B ∧ ∀ j ∈ S, B j = A j from
    a (Fintype.card I) S (Nat.le_add_left ..) A p
  intro n
  induction n with
  | zero =>
    intro T h B q
    have j := eq_of_subset_of_card_le (subset_univ T) (by rw [card_univ]; simpa using h)
    subst T
    exact ⟨B,q,fun _ _ => rfl⟩
  | succ n ih =>
    intro T h B q
    by_cases w : T = univ
    · subst T; exact ⟨B,q,fun _ _ => rfl⟩
    obtain ⟨i,_,u⟩ := not_subset.mp (show ¬univ ⊆ T from fun r => w (Subset.antisymm (subset_univ _) r))
    have r : (insert i T).card = T.card+1 := card_insert_of_notMem u
    have j : k ≤ (univ \ T.biUnion B).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,q.total]
      have v := (Nat.mul_le_mul_right k (card_le_univ (insert i T))).trans m
      rw [r,add_mul,one_mul] at v
      omega
    obtain ⟨X,d,s⟩ := exists_subset_card_eq j
    obtain ⟨C,o,_,f⟩ := q.add u s (disjoint_left.mpr fun _ h => (mem_sdiff.mp (d h)).2)
    obtain ⟨D,g,t⟩ := ih (insert i T) (by omega) C o
    exact ⟨D,g,fun x y => (t _ (mem_insert_of_mem y)).trans (f x y)⟩

end FracDenom.Doubling
