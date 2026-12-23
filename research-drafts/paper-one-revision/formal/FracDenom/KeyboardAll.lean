/-
One drawing for every setting, including both choices at the marks.
-/
import FracDenom.KeyboardOrder

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed
variable {P Q : Ends} {N k : ℕ}
variable {M q r : ℕ}
variable [Fintype V] [Fintype I]

lemma close_degree (p : Upper G a b done) : DegLE (G ⊔ edge a b) 5 := by
  intro t
  by_cases k : t = a ∨ t = b
  · classical
    let m := if t = a then b else a
    have h : (G ⊔ edge a b).neighborSet t ⊆ insert m (G.neighborSet t) := by
      rintro z (g|g)
      · exact .inr g
      left
      rw [edge_adj] at g
      unfold m
      split <;> grind
    have u : (G.neighborSet t).ncard ≤ 4 :=
      k.elim (fun r => r.symm ▸ p.first) (fun r => r.symm ▸ p.second)
    exact (Set.ncard_le_ncard h).trans ((Set.ncard_insert_le ..).trans (Nat.succ_le_succ u))
  refine (Set.ncard_le_ncard ?_).trans (p.degree t)
  rintro z (g|g)
  · exact g
  exact (k (((edge_adj ..).mp g).1.imp And.left And.left)).elim

structure Good (G : SimpleGraph V) (g : V → ℝ × ℝ) : Prop where
  two : TwoConnected G
  degree : DegLE G 5
  drawing : IsStraightLineEmbedding G g
  width : TreewidthLE G 3
  path : PathwidthLE G 4

theorem uniform (p : Panel G a b e done S) :
    ∃ g, ∀ T i, Good (flip (select G e T) a b i) g := by
  obtain ⟨g,h⟩ := p.upper.plane
  refine ⟨g,fun T i => ?_⟩
  have j : select G e T ≤ select G e univ := select_mono G e (subset_univ _)
  have u : flip (select G e T) a b i ≤ select G e univ ⊔ edge a b := by
    cases i
    · exact j.trans le_sup_left
    · exact sup_le_sup j le_rfl
  have t : G ≤ flip (select G e T) a b i := by
    have v : G ≤ select G e T := le_sup_left
    cases i
    · exact v
    · exact v.trans le_sup_left
  exact ⟨(survive_mono p.lower t).full p.order,DegLE.mono u (close_degree p.upper),
    ⟨h.1,fun a b c g => h.2.1 a b c (u g),fun a b c d g z => h.2.2 a b c d (u g) (u z)⟩,
    p.upper.width.mono u,p.upper.path.path.mono u⟩

lemma clean_edge (p : Panel G a b e done S) (T : Finset I) :
    ¬ (select G e T).Adj a b :=
  fun t => p.upper.missing (select_mono G e (subset_univ T) t)

lemma has_triangle (p : Panel G a b e done S) (T : Finset I) :
    ∃ v, TriangleAt (select G e T) v := by
  obtain ⟨i,j,k,h,v,t⟩ := p.triangle
  exact ⟨i,j,k,.inl h,.inl v,.inl t⟩

end FracDenom.Keyboard
