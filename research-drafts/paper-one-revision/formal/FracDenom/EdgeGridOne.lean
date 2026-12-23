/-
The one-layer classification is a single triangle on all rows.
-/
import FracDenom.EdgeGridFourth

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

omit [Fintype V] [Fintype I] in
theorem triangle_meet (h : Z.card = 3) (k : e.card = 2)
    (p : ∀ f ∈ pairs Z, Meet e f) : e ∈ pairs Z := by
  have w : (Z \ e).card ≤ 1 := by
    by_contra! a
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (Z \ e).card)
    obtain ⟨y,hy,d⟩ := exists_mem_ne a x
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    obtain ⟨l,r⟩ := mem_sdiff.mp hy
    exact (meet_pair.mp (p _ (in_pair u l d.symm))).elim v r
  have i := card_sdiff_add_card_inter Z e
  have g : Z ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact mem_powersetCard.mpr ⟨g ▸ (show Z ∩ e ⊆ Z from inter_subset_left),k⟩

theorem Cover.one_numbers (p : Cover 1 P R M T) : (zeros P).card = 3 ∧ M.card = 1 := by
  rcases p.one_box with g|⟨a,b⟩|⟨a,b,d⟩
  · exact g
  · exact (p.not_four a b).elim
  exact (p.not_two_rows a b d).elim

structure One (P : V → ℕ) (R : I → ℕ) (M : Finset Ω)
    (T : Ω → I → Finset (Finset V)) : Prop where
  three : (zeros P).card = 3
  small : ∀ b, P b ≤ 1
  none : ∀ r, R r = 0
  single : M.card = 1
  triangle : ∀ o ∈ M, ∀ r, T o r = pairs (zeros P)

theorem Cover.one (p : Cover 1 P R M T) : One P R M T := by
  obtain ⟨a,b⟩ := p.one_numbers
  have k := p.one_le
  have z (r : I) : R r = 0 := by
    have q := single_le_sum (s:=univ) (f:=R) (fun _ _ => Nat.zero_le _) (mem_univ r)
    omega
  have g (o) (ho : o ∈ M) (r) : pairs (zeros P) ⊆ T o r := by
    have hs := eq_of_subset_of_card_le (singleton_subset_iff.mpr ho) (by rw [card_singleton,b])
    intro e he
    obtain ⟨u,hu⟩ := card_pos.mp (p.zero_edge he (mem_zeros.mpr (z r)))
    obtain ⟨l,w⟩ := mem_filter.mp hu
    rw [← hs,mem_singleton] at l
    exact l ▸ w
  refine ⟨a,zeros_eq ?_,z,b,fun o ho r => Subset.antisymm ?_ (g o ho r)⟩
  · rw [p.double]
    have := p.total
    omega
  intro e he
  obtain ⟨s,d,_⟩ := (p.free o ho).row r
  exact triangle_meet a ((p.free o ho).edge he)
    fun f hf => (p.free o ho).cross d.symm he (g o ho s hf)

end FracDenom.EdgeGrid
