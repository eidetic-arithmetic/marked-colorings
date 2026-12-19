/-
Copy an input alphabet both inside and outside the central
list, reserving the excess as unused letters outside.
-/
import FracDenom.SpokeLists
import FracDenom.Reach

open SimpleGraph Finset
namespace FracDenom.Spokes
open Excess

variable {V Ω : Type} {G : SimpleGraph V} {s m b k d : ℕ}

theorem alphabets (z : ℕ) (h : HasFold G s k) (hl : s ≤ m*d) (hu : k ≤ b*d+2*s) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (A : State Ω k) (B : V → State Ω k),
      Fintype.card Ω = 2*k+z ∧ Fits G m b d A B := by
  classical
  obtain ⟨U,hU,hk,⟨F⟩⟩ := h
  let L : U ↪ U ⊕ (U ⊕ Fin z) := ⟨Sum.inl,Sum.inl_injective⟩
  let R : U ↪ U ⊕ (U ⊕ Fin z) := ⟨fun x => .inr (.inl x),
    fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let A : State (U ⊕ (U ⊕ Fin z)) k := ⟨univ.map L,by simp [hk]⟩
  let X (i) := (F.colors i).map L
  let Y (i) := (F.colors i).map R
  have hs : Split A X Y := by
    refine ⟨fun i => map_subset_map.mpr (subset_univ _),fun i => ?_,fun i => by simp [X,Y]⟩
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    obtain ⟨y,_,hy⟩ := mem_map.mp hz'
    cases hy
  have hv := Valid.independent (G := G) hs (s := s) (fun i => by simp [X,F.size]) hl hu
    (fun _ _ e => (disjoint_map _).mpr (F.separate e))
    (fun _ _ e => (disjoint_map _).mpr (F.separate e))
  obtain ⟨B,hB,_⟩ := hv.encode
  exact ⟨U ⊕ (U ⊕ Fin z),inferInstance,inferInstance,A,B,by simp [hk]; omega,hB⟩

theorem copies (h : HasFold G s k) (hl : s ≤ m*d) (hu : k ≤ b*d+2*s) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (A : State Ω k) (B : V → State Ω k),
      Fintype.card Ω = 2*k+d ∧ Fits G m b d A B :=
  alphabets d h hl hu

theorem lift (hm : 0 < m) (h : HasFold G s k) (hl : s ≤ m*d) (hu : k ≤ b*d+2*s) :
    HasFold (graph G m b) k (2*k+d) := by
  obtain ⟨Ω,f,t,A,B,hn,h⟩ := copies h hl hu
  obtain ⟨F,_⟩ := h.fill hm hn
  exact ⟨Ω,f,hn,⟨F⟩⟩

theorem subpalette [DecidableEq Ω] (G : SimpleGraph V) (A : Finset Ω) (X : V → Finset Ω)
    (hk : s ≤ A.card) (ha : ∀ i, X i ⊆ A)
    (hs : ∀ ⦃i j⦄, G.Adj i j → s ≤ (X i).card)
    (he : ∀ ⦃i j⦄, G.Adj i j → Disjoint (X i) (X j)) :
    HasFold G s A.card := by
  classical
  have h (i) : ∃ C : Finset Ω, C ⊆ A ∧ C.card = s ∧ ∀ j, G.Adj i j → C ⊆ X i := by
    by_cases hh : ∃ j, G.Adj i j
    · obtain ⟨j,hj⟩ := hh
      obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (hs hj)
      exact ⟨C,hC.trans (ha _),hc,fun _ _ => hC⟩
    obtain ⟨C,hC,hc⟩ := exists_subset_card_eq hk
    exact ⟨C,hC,hc,fun j hj => (hh ⟨j,hj⟩).elim⟩
  choose C hc hf hh using h
  refine ⟨A,_,Fintype.card_coe _,⟨⟨fun i => (C i).subtype (· ∈ A),?_,?_⟩⟩⟩
  · intro i
    rw [card_subtype,filter_true_of_mem (fun _ h => hc i h),hf]
  intro i j e
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp (he e) (hh _ _ e (show x.val ∈ C i by simpa using hx))
    (hh _ _ e.symm (show x.val ∈ C j by simpa using hy))

theorem Fits.tight [DecidableEq Ω] {A : State Ω k} {B : V → State Ω k}
    (h : Fits G m b d A B) (hk : k = (2*m+b)*d) : HasFold G (m*d) k := by
  rw [← A.property]
  refine subpalette G _ (lost A B) ?_ (fun _ => sdiff_subset)
    (fun _ _ e => (h.rigid e hk).1.ge) (fun _ _ e => (h.rigid e hk).2.2.1)
  rw [A.property,hk,add_mul,mul_assoc]; omega

theorem exact_fold (G : SimpleGraph V) (hm : 0 < m) (b d : ℕ) :
    HasFold (graph G m b) ((2*m+b)*d) (2*((2*m+b)*d)+d) ↔
      HasFold G (m*d) ((2*m+b)*d) := by
  classical
  constructor
  · rintro ⟨Ω,f,hn,⟨F⟩⟩
    exact (read hm hn F).tight rfl
  intro h
  apply lift hm h le_rfl
  rw [add_mul,mul_assoc]; omega

end FracDenom.Spokes
