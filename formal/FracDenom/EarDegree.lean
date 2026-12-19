/-
The extra path raises the degrees of its ends by one. Every new
vertex has two neighbors.
-/
import FracDenom.EarGraph

open SimpleGraph
namespace FracDenom.Ear
open Theta

variable {V : Type} {G : SimpleGraph V} {a b x : V} {n : ℕ}

theorem old_neighbors {q : Vertex V n} (h : (graph G a b n).Adj (.inl x) q) :
    q ∈ old V n '' (G.neighborSet x) ∨ (a = x ∧ q = row a b n 1) ∨
    (b = x ∧ q = row a b n n) := by
  rcases kinds h with ⟨i,j,e,hi,rfl⟩|⟨i,hi,he⟩
  · have := Sum.inl.inj hi
    subst i
    exact Or.inl ⟨j,e,rfl⟩
  · rcases he with ⟨ha,rfl⟩|⟨ha,rfl⟩
    · obtain ⟨rfl,e⟩|⟨e,_⟩ := old_row (by omega) ha.symm
      · exact Or.inr (Or.inl ⟨e,rfl⟩)
      · omega
    · obtain ⟨e,_⟩|⟨e,h⟩ := old_row (by omega) ha.symm
      · omega
      · rw [show i = n by omega]
        exact Or.inr (Or.inr ⟨h,rfl⟩)

theorem new_neighbors (k : Fin n) :
    (graph G a b n).neighborSet (.inr k) ⊆ {row a b n k.val,row a b n (k.val+2)} := by
  intro q h
  rcases kinds h with ⟨_,_,_,e,_⟩|⟨i,hi,he⟩
  · contradiction
  rcases he with ⟨ha,rfl⟩|⟨ha,rfl⟩
  · rw [new_row ha.symm]; exact Or.inr rfl
  · have := new_row ha.symm
    rw [show i = k.val by omega]; exact Or.inl rfl

theorem degree [Finite V] (n : ℕ) (hg : DegLE G 3) (hab : a ≠ b)
    (ha : (G.neighborSet a).ncard ≤ 2) (hb : (G.neighborSet b).ncard ≤ 2) :
    DegLE (graph G a b n) 3 := by
  classical
  rintro (x|k)
  · let S := old V n '' G.neighborSet x
    have hs : S.ncard ≤ (G.neighborSet x).ncard := Set.ncard_image_le (Set.toFinite _)
    by_cases hx : a = x
    · subst x
      have he : (graph G a b n).neighborSet (.inl a) ⊆ insert (row a b n 1) S := by
        intro q h
        rcases old_neighbors h with e|⟨_,e⟩|⟨e,_⟩
        · exact Or.inr e
        · exact Or.inl e
        · exact (hab e.symm).elim
      exact (Set.ncard_le_ncard he).trans ((Set.ncard_insert_le ..).trans
        (Nat.succ_le_succ (hs.trans ha)))
    by_cases hy : b = x
    · subst x
      have he : (graph G a b n).neighborSet (.inl b) ⊆ insert (row a b n n) S := by
        intro q h
        rcases old_neighbors h with e|⟨e,_⟩|⟨_,e⟩
        · exact Or.inr e
        · exact (hx e).elim
        · exact Or.inl e
      exact (Set.ncard_le_ncard he).trans ((Set.ncard_insert_le ..).trans
        (Nat.succ_le_succ (hs.trans hb)))
    have he : (graph G a b n).neighborSet (.inl x) ⊆ S := by
      intro q h
      rcases old_neighbors h with e|⟨e,_⟩|⟨e,_⟩
      · exact e
      · exact (hx e).elim
      · exact (hy e).elim
    exact (Set.ncard_le_ncard he).trans (hs.trans (hg x))
  · exact (Set.ncard_le_ncard (new_neighbors k)).trans
      ((Set.ncard_insert_le ..).trans (by simp))

end FracDenom.Ear
