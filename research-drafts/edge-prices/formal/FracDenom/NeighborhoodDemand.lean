/-
Multicoloring with separate demands on the common neighbors.
-/
import FracDenom.NeighborhoodCore

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}

def Serves (K : SimpleGraph W) (u : W → ℕ) (m : ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (L : W → Finset Ω), Fintype.card Ω = m ∧
    (∀ w, u w ≤ #(L w)) ∧ ∀ ⦃x y⦄, K.Adj x y → Disjoint (L x) (L y)

def Budget [Fintype I] (K : SimpleGraph W) (ρ : W → I) (s d n : ℕ) :=
  ∃ (t : I → ℕ) (m : ℕ), 2*(∑ i, t i) ≤ d ∧ Serves K (t ∘ ρ) m ∧
    (Fintype.card I+1)*s + d + m ≤ n + ∑ i, t i

variable {u v : W → ℕ}

lemma Serves.decrease (h : Serves K u m) (g : ∀ w, v w ≤ u w) :
    Serves K v m := by
  obtain ⟨Ω,i,L,e,a,b⟩ := h
  exact ⟨Ω,i,L,e,fun w => (g w).trans (a w),b⟩

theorem constant : Serves K (fun _ => s) m ↔ HasFold K s m := by
  classical
  constructor
  · rintro ⟨Ω,i,L,e,a,b⟩
    obtain ⟨f,-⟩ := Fold.trim L a b
    exact ⟨Ω,i,e,⟨f⟩⟩
  rintro ⟨Ω,i,e,⟨f⟩⟩
  exact ⟨Ω,i,f.colors,e,fun w => (f.size w).ge,f.separate⟩

theorem portion [DecidableEq Ω] (B : Finset Ω) (F : W → Finset Ω)
    (h : ∀ w, u w ≤ #(F w ∩ B)) (k : ∀ ⦃x y⦄, K.Adj x y → Disjoint (F x) (F y)) :
    Serves K u #B := by
  refine ⟨B,inferInstance,fun w => (F w).subtype (· ∈ B),Fintype.card_coe _,?_,?_⟩
  · intro w
    rw [card_subtype]
    exact h w
  · intro x y a
    refine disjoint_left.mpr ?_
    intro i j l
    exact disjoint_left.mp (k a)
      (show i.val ∈ F x by simpa using j) (show i.val ∈ F y by simpa using l)

theorem relocate (h : Serves K u m) (B : Finset Ω) (l : m ≤ #B) :
    ∃ L : W → Finset Ω, (∀ w, L w ⊆ B) ∧ (∀ w, #(L w) = u w) ∧
      ∀ ⦃x y⦄, K.Adj x y → Disjoint (L x) (L y) := by
  classical
  obtain ⟨J,i,F,rfl,z,k⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (l.trans_eq (Fintype.card_coe _).symm)
  let g : J ↪ Ω := e.trans (Function.Embedding.subtype _)
  choose E s c using fun w => exists_subset_card_eq (z w)
  refine ⟨fun w => (E w).map g,?_,fun w => (card_map ..).trans (c w),?_⟩
  · intro w a ha
    obtain ⟨t,_,rfl⟩ := mem_map.mp ha
    exact (e t).property
  intro x y a
  refine disjoint_left.mpr ?_
  intro j m n
  obtain ⟨t,ht,rfl⟩ := mem_map.mp m
  exact disjoint_left.mp (k a) (s x ht) (s y ((mem_map' g).mp n))

end FracDenom.Neighborhood
