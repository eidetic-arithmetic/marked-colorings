/-
Appending a private two-edge path to each observation site.
Sites may coincide in the input, including the initial choice
where all paths start at one vertex.
-/
import FracDenom.LowSpace

open SimpleGraph Finset
namespace FracDenom.Low
open Swing Switch Interpolation

variable {V I : Type} {G : SimpleGraph V} {a : I → V} {n s : ℕ} {f : ℕ → ℕ}

def extend (G : SimpleGraph V) (a : I → V) : SimpleGraph (Room V I) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (i,b) | .inr (i,b), .inl u => u = a i ∧ b = false
    | .inr (i,b), .inr (j,c) => i = j ∧ b ≠ c
  symm.symm
    | .inl _,.inl _ => G.adj_symm
    | .inl _,.inr _ | .inr _,.inl _ => id
    | .inr _,.inr _ => fun h => ⟨h.1.symm,Ne.symm h.2⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr _ => fun h => h.2 rfl

theorem connected (hc : G.Connected) (a : I → V) : (extend G a).Connected := by
  obtain ⟨x⟩ := hc.nonempty
  rw [connected_iff_exists_forall_reachable]
  let h : G →g extend G a := ⟨Sum.inl,fun e => e⟩
  have hi (i : I) : (extend G a).Adj (.inl (a i)) (.inr (i,false)) := ⟨rfl,rfl⟩
  have he (i : I) : (extend G a).Reachable (.inl x) (.inr (i,false)) :=
    ((hc x (a i)).map h).trans (hi i).reachable
  refine ⟨.inl x,?_⟩
  rintro (u | ⟨i,_|_⟩)
  · exact (hc x u).map h
  · exact he i
  exact (he i).trans (Adj.reachable
    (show (extend G a).Adj (.inr (i,false)) (.inr (i,true)) from ⟨rfl,by decide⟩))

theorem keeps (h : Floor G f) (a : I → V) : Floor (extend G a) f := by
  rintro t k ⟨Ω,i,hk,⟨u⟩⟩
  exact h ⟨Ω,i,hk,⟨u.pull Sum.inl (fun _ _ e => e)⟩⟩

theorem accepts {X Y : I → Palette n s} (h : Supports G a X)
    (hn : 2*s ≤ n) (hd : ∀ j, near (X j) (Y j)) :
    Supports (extend G a) (outer V) Y := by
  obtain ⟨u,hu⟩ := h
  choose Z hz hy using fun j => nearby hn (hd j)
  let C : Room V I → Finset (Fin n)
    | .inl v => u.colors v
    | .inr (j,false) => (Z j).val
    | .inr (j,true) => (Y j).val
  have hs (y) : (C y).card = s := by
    rcases y with _|⟨_,_|_⟩ <;> simp [C,u.size]
  have he : ∀ ⦃y z⦄, (extend G a).Adj y z → Disjoint (C y) (C z) := by
    rintro (x | ⟨j,b⟩) (v | ⟨k,d⟩) e
    · exact u.separate e
    · obtain ⟨rfl,rfl⟩ := e
      change Disjoint (u.colors (a k)) _
      rw [hu]
      exact (hz k).symm
    · obtain ⟨rfl,rfl⟩ := e
      change Disjoint _ (u.colors (a j))
      rw [hu]
      exact hz j
    obtain ⟨rfl,h'⟩ := e
    cases b <;> cases d
    · exact (h' rfl).elim
    · exact hy j
    · exact (hy j).symm
    · exact (h' rfl).elim
  exact ⟨⟨C,hs,he⟩,fun _ => rfl⟩

end FracDenom.Low
