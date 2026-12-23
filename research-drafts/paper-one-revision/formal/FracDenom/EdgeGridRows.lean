/-
Free supports, their restrictions, and counting by rows.
-/
import FracDenom.EdgeGridThin

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {T U : I → Finset (Finset V)}

structure Free (T : I → Finset (Finset V)) : Prop where
  edge : ∀ {r e}, e ∈ T r → e.card = 2
  cross : ∀ {r s}, r ≠ s → Cross (T r) (T s)
  letter : ∀ b, ∃ r, ∃ e ∈ T r, b ∉ e
  row : ∀ r, ∃ s, s ≠ r ∧ (T s).Nonempty

noncomputable def box (T : I → Finset (Finset V)) (S : Finset V) (r : I) :=
  T r ∩ pairs S

noncomputable def pool (T : I → Finset (Finset V)) (Y : Finset I) := Y.biUnion T

noncomputable def rows (T : I → Finset (Finset V)) (Y : Finset I) :=
  ∑ r ∈ Y, (T r).card

theorem mem_pool : e ∈ pool T Y ↔ ∃ r ∈ Y, e ∈ T r := mem_biUnion

theorem box_sub (T : I → Finset (Finset V)) (S : Finset V) (r) : box T S r ⊆ T r :=
  inter_subset_left

theorem box_in (T : I → Finset (Finset V)) (S : Finset V) (r) : box T S r ⊆ pairs S :=
  inter_subset_right

theorem box_edge (T : I → Finset (Finset V)) (S : Finset V) (r) :
    ∀ e ∈ box T S r, e.card = 2 := fun _ he => (mem_powersetCard.mp (box_in T S r he)).2

theorem pool_in (T : I → Finset (Finset V)) (S : Finset V) (Y : Finset I) :
    pool (box T S) Y ⊆ pairs S := by
  intro e he
  obtain ⟨r,_,k⟩ := mem_pool.mp he
  exact box_in T S r k

theorem Free.in_all [Fintype V] (p : Free T) (r : I) : T r ⊆ pairs univ :=
  fun _ h => mem_powersetCard.mpr ⟨subset_univ _,p.edge h⟩

theorem Free.whole [Fintype V] (p : Free T) : box T univ = T :=
  funext fun r => inter_eq_left.mpr (p.in_all r)

theorem rows_le (k : ℕ) (p : ∀ r ∈ Y, (T r).card ≤ k) : rows T Y ≤ k * Y.card := by
  have := sum_le_sum p
  simpa [rows,smul_eq_mul,mul_comm] using this

theorem rows_at (k : ℕ) (h : r ∈ Y) (p : ∀ s ∈ Y, s ≠ r → (T s).card ≤ k) :
    rows T Y ≤ (T r).card + k * (Y.card-1) := by
  have q := rows_le (Y:=Y.erase r) k (T:=T)
    fun s hs => p s (mem_erase.mp hs).2 (mem_erase.mp hs).1
  unfold rows at *
  rw [card_erase_of_mem h] at q
  rw [← add_sum_erase _ _ h]
  omega

theorem Free.row_bound (p : Free T) (d : 2 ≤ S.card) (r : I) :
    (box T S r).card ≤ 2*S.card-3 := by
  obtain ⟨s,n,e,h⟩ := p.row r
  exact meet_le (box_in T S r) d (p.edge h) fun _ l => p.cross n.symm (box_sub T S r l) h

theorem Free.sub_cross (p : Free T) (S : Finset V) (h : r ≠ s) :
    Cross (box T S r) (box T S s) :=
  fun _ he _ hf => p.cross h (box_sub T S r he) (box_sub T S s hf)

theorem Free.outside (p : Free T) (S : Finset V) (Y : Finset I) (r : I) :
    Cross (box T S r) (pool (box T S) (Y.erase r)) := by
  intro e he f hf
  obtain ⟨s,h,k⟩ := mem_pool.mp hf
  exact p.sub_cross S (mem_erase.mp h).1.symm he k

theorem Free.split_pool (p : Free T) (m : Split (pool (box T S) Y)) :
    ∃ r ∈ Y, Split (box T S r) := by
  obtain ⟨e,h,f,k,d⟩ := m
  obtain ⟨r,n,a⟩ := mem_pool.mp h
  obtain ⟨s,_,b⟩ := mem_pool.mp k
  have : r = s := by
    by_contra w
    exact (p.sub_cross S w a b).not_disjoint d
  subst s
  exact ⟨r,n,e,a,f,b,d⟩

end FracDenom.EdgeGrid
