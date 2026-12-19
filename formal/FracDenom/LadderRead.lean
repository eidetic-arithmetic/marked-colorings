/-
Every short intersection is inside the exterior of either
neighboring long rung. This pins one signal along the ladder at
the threshold and bounds the telescoping loss at any higher price.
-/
import FracDenom.LadderCell

open SimpleGraph Finset
namespace FracDenom.Ladder
open Theta (Port)

variable {D k d m i j : ℕ} {Ω V : Type} {G : SimpleGraph V}

theorem along (f : ℕ → V) (h : ∀ i < m, G.Adj (f i) (f (i+1))) :
    ∃ w : G.Walk (f 0) (f m), w.length = m := by
  induction m with
  | zero => exact ⟨.nil,rfl⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih (fun i he => h i (by omega))
    exact ⟨w.concat (h m (by omega)),by rw [Walk.length_concat,hw]⟩

theorem vertical (hi : i ≤ 6*D) :
    ∃ w : (block D).Walk (left D i) (right D i), w.length = span D i :=
  along (pos D i) (fun _ => rung hi)

variable [Fintype Ω] [DecidableEq Ω]

def core (f : Fold (block D) Ω k) (i : ℕ) :=
  f.colors (left D (2*i)) ∩ f.colors (right D (2*i))

def outside (f : Fold (block D) Ω k) (i : ℕ) :=
  univ \ (f.colors (left D (2*i+1)) ∪ f.colors (right D (2*i+1)))

variable (f : Fold (block D) Ω k) (hn : Fintype.card Ω = 2*k+d)

theorem inside (hi : i < 3*D) :
    core f i ∪ core f (i+1) ⊆ outside f i := by
  have h : 2*i < 6*D := by omega
  have j : 2*i+1 < 6*D := by omega
  have hp : Disjoint (core f i ∪ core f (i+1))
      (f.colors (left D (2*i+1)) ∪ f.colors (right D (2*i+1))) := by
    unfold core
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,?_⟩,disjoint_union_right.mpr ⟨?_,?_⟩⟩
    · exact (f.separate (rail₀ h)).mono_left inter_subset_left
    · exact (f.separate (rail₁ h)).mono_left inter_subset_right
    · exact (f.separate (rail₀ j).symm).mono_left inter_subset_left
    · exact (f.separate (rail₁ j).symm).mono_left inter_subset_right
  exact fun z hz => mem_sdiff.mpr ⟨mem_univ z,disjoint_left.mp hp hz⟩

include f hn

theorem core_size (hi : i ≤ 3*D) : k ≤ (core f i).card+D*d := by
  obtain ⟨p,hp⟩ := vertical (D := D) (i := 2*i) (by omega)
  rw [short] at hp
  exact (Two.necessary (δ := d) (s := k) (G := block D)
    (z := f.joint (left D (2*i)) (right D (2*i))) ⟨Ω,_,_,f,hn,fun _ => rfl⟩).2.2.1 p hp

theorem outside_size (hi : i < 3*D) : (outside f i).card ≤ (2*D+1)*d := by
  obtain ⟨p,hp⟩ := vertical (D := D) (i := 2*i+1) (by omega)
  let a := left D (2*i+1)
  let b := right D (2*i+1)
  rw [long,show 4*D+1 = 2*(2*D)+1 by omega] at hp
  have hi' := (Two.necessary (δ := d) (s := k) (G := block D) (z := f.joint a b)
    ⟨Ω,_,_,f,hn,fun _ => rfl⟩).2.2.2 p hp
  have hj := card_union_add_card_inter (f.colors a) (f.colors b)
  have he := card_sdiff_add_card_eq_card (subset_univ (f.colors a ∪ f.colors b))
  rw [card_univ,hn] at he
  rw [f.size,f.size] at hj
  unfold Fold.joint at hi'
  change (univ \ (f.colors a ∪ f.colors b)).card ≤ _
  rw [add_mul,one_mul]
  omega

theorem floor (hd : 0 < D) : k ≤ (3*D+1)*d := by
  have hi : 0 < 3*D := by omega
  have hc := core_size f hn hi.le
  have hu := (card_le_card (subset_union_left.trans (inside f hi))).trans (outside_size f hn hi)
  rw [add_mul,mul_assoc,one_mul] at hu ⊢
  omega

theorem loss (hi : i ≤ 3*D) :
    (core f 0 \ core f i).card ≤ i*((3*D+1)*d-k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hv := core_size f hn hi
    have hu := (card_le_card (inside f hi)).trans (outside_size f hn hi)
    have hc := card_sdiff_add_card_inter (core f i) (core f (i+1))
    have he := card_union_add_card_inter (core f i) (core f (i+1))
    have hs : core f 0 \ core f (i+1) ⊆ (core f 0 \ core f i) ∪ (core f i \ core f (i+1)) := by
      intro z hz
      simp only [mem_sdiff,mem_union] at *
      tauto
    have hl := (card_le_card hs).trans (card_union_le ..)
    have ht := ih (by omega)
    rw [add_mul,mul_assoc,one_mul] at hu
    rw [Nat.succ_mul]
    rw [add_mul,mul_assoc,one_mul] at ht ⊢
    omega

theorem exact_core (hd : 0 < D) (hk : k = (3*D+1)*d) (hi : i ≤ 3*D) :
    core f i = core f 0 ∧ (core f i).card = (2*D+1)*d := by
  have hh := loss f hn hi
  rw [Nat.sub_eq_zero_of_le hk.ge,mul_zero] at hh
  have he : core f 0 ⊆ core f i := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hl := core_size f hn (i := 0) (by omega)
  have hu : (core f i).card ≤ (2*D+1)*d := by
    by_cases h : i < 3*D
    · exact (card_le_card (subset_union_left.trans (inside f h))).trans (outside_size f hn h)
    cases i with
    | zero => omega
    | succ i => exact (card_le_card (subset_union_right.trans (inside f hi))).trans (outside_size f hn hi)
  have hc := card_le_card he
  rw [add_mul,mul_assoc,one_mul] at hu hk ⊢
  exact ⟨(eq_of_subset_of_card_le he (by omega)).symm,by omega⟩

end FracDenom.Ladder
