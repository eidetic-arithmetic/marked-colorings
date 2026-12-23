/-
The lower graph controls deletion and the upper graph controls geometry.
-/
import FracDenom.KeyboardProgram
import FracDenom.AmplifierCost

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed

structure Ends where
  left : ℕ
  right : ℕ
  clean : Bool

def ready : Ends := ⟨2,2,true⟩
def used : Ends := ⟨3,2,false⟩
def done : Ends := ⟨4,4,true⟩

def extra (P : Ends) (x : Face n) := if x = 0 then P.left else if x = 1 then P.right else 0

structure Upper (G : SimpleGraph V) (a b : V) (P : Ends) : Prop where
  missing : ¬ G.Adj a b
  degree : DegLE G 5
  first : (G.neighborSet a).ncard ≤ P.left
  second : (G.neighborSet b).ncard ≤ P.right
  plane : IsPlanar (G ⊔ edge a b)
  width : TreewidthLE (G ⊔ edge a b) 3
  path : Last G a b 4

structure Layout (H : SimpleGraph (Face n)) (x y : Face n) (P Q : Ends) : Prop where
  ne : x ≠ y
  missing : ¬ H.Adj x y
  degree : DegLE H 5
  first : P.left + (H.neighborSet 0).ncard ≤ 5
  second : P.right + (H.neighborSet 1).ncard ≤ 5
  firstOut : extra P x + (H.neighborSet x).ncard ≤ Q.left
  secondOut : extra P y + (H.neighborSet y).ncard ≤ Q.right
  plane : ∃ g z, IsStraightLineEmbedding (H ⊔ edge x y) g ∧ Span g z
  width : ∀ {V : Type} {G : SimpleGraph V} {a b : V} (d : a ≠ b),
    TreewidthLE (G ⊔ edge a b) 3 → TreewidthLE (graph G d (H ⊔ edge x y)) 3
  path : Segment H x y 4

variable {P Q : Ends}

lemma still_open (d : a ≠ b) (g : ¬ G.Adj a b) (h : ¬ H.Adj x y) :
    ¬ (graph G d H).Adj (link d n x) (link d n y) := by
  intro r
  rcases choices r with ⟨i,j,k,b₁,b₂⟩|⟨i,j,k,b₁,b₂⟩
  · rcases overlap b₁.symm with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      rcases overlap b₂.symm with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact k.ne rfl
    · exact g k
    · exact g k.symm
    · exact k.ne rfl
  exact h ((link d n).injective b₁ ▸ (link d n).injective b₂ ▸ k)

variable [Fintype V]

lemma local_degree (h : Upper G a b P) (d : a ≠ b) (H : SimpleGraph (Face n)) (z : Face n) :
    ((graph G d H).neighborSet (link d n z)).ncard ≤ extra P z + (H.neighborSet z).ncard := by
  by_cases e : z = 0
  · subst z
    simpa [extra] using (common_degree G d H (zero (e := d))).trans (Nat.add_le_add_right h.first _)
  by_cases k : z = 1
  · subst z
    simpa [extra,e] using (common_degree G d H (one (e := d))).trans (Nat.add_le_add_right h.second _)
  simpa [extra,e,k] using fresh_degree G d H e k

theorem upper_step (h : Upper G a b P) (d : a ≠ b) (c : Layout H x y P Q) :
    Upper (graph G d H) (link d n x) (link d n y) Q := by
  refine ⟨still_open d h.missing c.missing,
    limit d h.degree c.degree ((Nat.add_le_add_right h.first _).trans c.first)
      ((Nat.add_le_add_right h.second _).trans c.second),
    (local_degree h d H x).trans c.firstOut,(local_degree h d H y).trans c.secondOut,
    ?_,?_,h.path.insert d c.path⟩
  · obtain ⟨_,_,hg,hs⟩ := c.plane
    rw [← plus_edge _ _ _ c.ne]
    exact Seam.plane h.plane d h.missing hg hs
  · rw [← plus_edge _ _ _ c.ne]
    exact c.width _ h.width

end FracDenom.Keyboard
