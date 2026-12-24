/-
Disjoint base lists for the rows, and extra names for the common neighbors only.
-/
import FracDenom.NeighborhoodInside

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable [DecidableEq Ω] {A B C R : Finset Ω} {X Y : I → Finset Ω}
variable {D : Finset Ω} {P : I → Finset Ω} {L : W → Finset Ω}

def outer (ρ : W → I) (P : I → Finset Ω) (L : W → Finset Ω) : Node I W → Finset Ω
  | .left i | .right i => P i
  | .key w => P (ρ w) ∪ L w
  | _ => ∅

structure Outside (K : SimpleGraph W) (ρ : W → I) (D : Finset Ω)
    (s : ℕ) (t : I → ℕ) (P : I → Finset Ω) (L : W → Finset Ω) : Prop where
  base : Pieces D (fun i => s-t i) P
  fits : ∀ w, L w ⊆ D
  avoid : ∀ i w, Disjoint (P i) (L w)
  count : ∀ w, #(L w) = t (ρ w)
  sep : ∀ ⦃x y⦄, K.Adj x y → Disjoint (L x) (L y)

theorem choose_outside [Fintype I] (D : Finset Ω) (v : Serves K (t ∘ ρ) m)
    (h : m + ∑ i, (s-t i) ≤ #D) :
    ∃ P L, Outside K ρ D s t P L := by
  obtain ⟨S,i,e⟩ := exists_subset_card_eq (show m ≤ #D by omega)
  obtain ⟨L,l,c,b⟩ := relocate v S e.ge
  obtain ⟨P,p⟩ := pieces (D \ S)
    (show ∑ i, (s-t i) ≤ #(D \ S) by rw [card_sdiff_of_subset i]; omega)
  exact ⟨P,L,⟨fun j => (p.inside j).trans sdiff_subset,p.count,p.sep⟩,
    fun w => (l w).trans i,fun j w => sdiff_disjoint.mono (p.inside j) (l w),c,b⟩

theorem outside_data (p : Outside K ρ D s t P L) (v : Node I W) :
    outer ρ P L v ⊆ D := by
  cases v with
  | left i | right i => exact p.base.inside i
  | key w => exact union_subset (p.base.inside _) (p.fits w)
  | _ => exact empty_subset _

theorem outside_edges (p : Outside K ρ D s t P L) (k : Proper K ρ) {u v : Node I W}
    (g : (graph K ρ).Adj u v) :
    Disjoint (outer ρ P L u) (outer ρ P L v) := by
  cases u <;> cases v <;> simp [adj,relation,outer] at g ⊢
  all_goals first
    | exact p.base.sep g
    | exact ⟨p.base.sep g,p.avoid _ _⟩
    | exact ⟨p.base.sep g,(p.avoid _ _).symm⟩
    | exact ⟨⟨p.base.sep (k g),(p.avoid _ _).symm⟩,⟨p.avoid _ _,p.sep g⟩⟩

lemma row_sums [Fintype I] (h : ∀ i, t i ≤ s) :
    (∑ i, (s-t i)) + (∑ i, t i) = Fintype.card I*s := by
  rw [← sum_add_distrib]
  simp [Nat.sub_add_cancel (h _)]

theorem distribute [Fintype I] [Fintype Ω] (ha : #A = s) (hb : #B = s)
    (hd : #(A \ B) = d) (h : 2*(∑ i, t i) ≤ d)
    (v : Serves K (t ∘ ρ) m) (p : (Fintype.card I+1)*s+d+m ≤ Fintype.card Ω+∑ i, t i) :
    (∀ i, t i ≤ s) ∧ ∃ P L, Outside K ρ (univ \ (A ∪ B)) s t P L := by
  have g : ∀ i, t i ≤ s := by
    intro i
    have : t i ≤ ∑ j, t j := single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have : #(A \ B) ≤ #A := card_le_card sdiff_subset
    omega
  refine ⟨g,choose_outside _ v ?_⟩
  have := row_sums g
  have e := card_sdiff_add_card A B
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [Nat.succ_mul] at p
  omega

end FracDenom.Neighborhood
