/-
Start with a graph of the right minimum prices. Add a
separate two-edge arm per variable at a common vertex.
Each outer list can be prescribed independently.
-/
import FracDenom.TableRepeat

open SimpleGraph Finset
namespace FracDenom.Interpolation
variable {V I : Type} {s n : ℕ} {G : SimpleGraph V} {x : V}

abbrev Room (V I : Type) := V ⊕ (I × Bool)

def arms (I : Type) (G : SimpleGraph V) (x : V) : SimpleGraph (Room V I) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (_,b) | .inr (_,b), .inl u => u = x ∧ b = false
    | .inr (i,b), .inr (j,c) => i = j ∧ b ≠ c
  symm.symm
    | .inl _,.inl _ => G.adj_symm
    | .inl _,.inr _ | .inr _,.inl _ => id
    | .inr _,.inr _ => fun h => ⟨h.1.symm,Ne.symm h.2⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr _ => fun h => h.2 rfl

def outer (V : Type) (i : I) : Room V I := .inr (i,true)

theorem arm_connected (hc : G.Connected) (x : V) (I : Type) : (arms I G x).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let h : G →g arms I G x := ⟨Sum.inl,fun e => e⟩
  have hi (i : I) : (arms I G x).Adj (.inl x) (.inr (i,false)) := ⟨rfl,rfl⟩
  refine ⟨.inl x,?_⟩
  rintro (u | ⟨i,_|_⟩)
  · exact (hc x u).map h
  · exact (hi i).reachable
  exact (hi i).reachable.trans (Adj.reachable
    (show (arms I G x).Adj (.inr (i,false)) (.inr (i,true)) from ⟨rfl,by decide⟩))

theorem Floor.arms {f : ℕ → ℕ} (h : Floor G f) (x : V) (I : Type) :
    Floor (Interpolation.arms I G x) f := by
  rintro t k ⟨Ω,i,hk,⟨u⟩⟩
  exact h ⟨Ω,i,hk,⟨u.pull Sum.inl (fun _ _ e => e)⟩⟩

theorem arm_lists (ha : HasFold G s n) (hn : 3*s ≤ n) (x : V)
    (X : I → Palette n s) : Supports (arms I G x) (outer V) X := by
  classical
  obtain ⟨Ω,i,he,⟨v⟩⟩ := ha
  let u := v.relabel (Fintype.equivFinOfCardEq he)
  choose Z hz hy using fun j => spare hn ⟨u.colors x,u.size x⟩ (X j)
  let C : Room V I → Finset (Fin n)
    | .inl v => u.colors v
    | .inr (j,false) => (Z j).val
    | .inr (j,true) => (X j).val
  have hs (y) : (C y).card = s := by
    rcases y with _|⟨_,_|_⟩ <;> simp [C,u.size]
  have hd : ∀ ⦃y z⦄, (arms I G x).Adj y z → Disjoint (C y) (C z) := by
    rintro (a | ⟨j,b⟩) (c | ⟨k,d⟩) e
    · exact u.separate e
    · obtain ⟨rfl,rfl⟩ := e
      exact (hz k).symm
    · obtain ⟨rfl,rfl⟩ := e
      exact hz j
    obtain ⟨rfl,h⟩ := e
    cases b <;> cases d
    · exact (h rfl).elim
    · exact hy j
    · exact (hy j).symm
    · exact (h rfl).elim
  exact ⟨⟨C,hs,hd⟩,fun _ => rfl⟩

end FracDenom.Interpolation
