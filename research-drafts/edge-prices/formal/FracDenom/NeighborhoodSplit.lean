/-
Splitting the shared names of any marked fold between the two marks.
-/
import FracDenom.NeighborhoodArithmetic

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}


noncomputable def loss (x y : V) (s d e : ℕ) (v : V) : ℕ :=
  if v = x then s-d else if v = y then s-e else s

lemma on_closed {L : V → Finset Ω} (p : ∀ ⦃i j⦄, G.Adj i j → Disjoint (L i) (L j))
    (q : Disjoint (L x) (L y)) :
    ∀ ⦃i j⦄, (G ⊔ edge x y).Adj i j → Disjoint (L i) (L j) := by
  intro i j a
  rcases a with a | a
  · exact p a
  rcases (edge_adj ..).mp a with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
  · exact q
  exact q.symm

theorem split_loss (ne : x ≠ y) (p : pairCount G x y s n z) (l : d+m = z) :
    Serves (G ⊔ edge x y) (loss x y s d m) n := by
  obtain ⟨Ω,i,j,f,rfl,h⟩ := p
  let U := f.colors x ∩ f.colors y
  have e : #U = z := h ()
  obtain ⟨D,w,b⟩ := exists_subset_card_eq (show d ≤ #U by omega)
  let E := U \ D
  have k : #E = m := by rw [card_sdiff_of_subset w,e,b]; omega
  let L (v) := if v = x then f.colors v \ D
    else if v = y then f.colors v \ E else f.colors v
  have u (v) : L v ⊆ f.colors v := by
    unfold L
    split_ifs <;> first | exact sdiff_subset | exact Subset.rfl
  have a : D ⊆ f.colors x := w.trans inter_subset_left
  have c : E ⊆ f.colors y := sdiff_subset.trans inter_subset_right
  refine ⟨Ω,i,L,rfl,?_,on_closed (fun i j g => (f.separate g).mono (u i) (u j)) ?_⟩
  · intro v
    by_cases i : v = x
    · subst v
      simp [loss,L,card_sdiff_of_subset a,f.size,b]
    by_cases j : v = y
    · subst v
      simp [loss,L,ne.symm,card_sdiff_of_subset c,f.size,k]
    simp [loss,L,i,j,f.size]
  simp only [L,↓reduceIte,ne.symm]
  refine Finset.disjoint_left.mpr ?_
  intro o a b
  obtain ⟨i,j⟩ := mem_sdiff.mp a
  obtain ⟨v,w⟩ := mem_sdiff.mp b
  exact w (mem_sdiff.mpr ⟨mem_inter.mpr ⟨i,v⟩,j⟩)

end FracDenom.Neighborhood
