/-
The two extra marked lists cover complementary classes of ordinary vertices.
-/
import FracDenom.NeighborhoodSpill

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}


noncomputable def leftNeed (G : SimpleGraph V) (x y : V) (s n z : ℕ) :=
  side x (fun v => G.Adj y v ∧ ¬ G.Adj x v) s (n-z)

noncomputable def rightNeed (G : SimpleGraph V) (x y : V) (s n : ℕ) :=
  side y (fun v => v ≠ x ∧ ¬ G.Adj y v) s n

theorem cover_left (p : pairCount G x y s n z) (ne : x ≠ y) :
    Serves (G ⊔ edge x y) (leftNeed G x y s n z) (n-z) := by
  obtain ⟨Ω,i,j,f,rfl,g⟩ := p
  let U := f.colors x ∩ f.colors y
  have e : #U = z := g ()
  have b : #(univ \ U) = Fintype.card Ω - z := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,e]
  unfold leftNeed
  rw [← b]
  apply supply f (univ \ U) ne (by simp) (fun v h => h.2)
  intro v h o k
  exact mem_sdiff.mpr ⟨mem_univ _,fun r =>
    Finset.disjoint_left.mp (f.separate h.1.symm) k (mem_inter.mp r).2⟩

theorem cover_right (p : pairCount G x y s n z) (ne : x ≠ y) :
    Serves (G ⊔ edge x y) (rightNeed G x y s n) n := by
  obtain ⟨Ω,i,j,f,rfl,_⟩ := p
  unfold rightNeed
  rw [edge_comm,← card_univ]
  exact supply f univ ne.symm (by simp) (fun v h => h.2) (fun v _ => subset_univ _)

end FracDenom.Neighborhood
