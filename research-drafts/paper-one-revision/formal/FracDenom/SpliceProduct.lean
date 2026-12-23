/-
Color a product by either projection. A finite list of tests on
the first graph is protected by the ordinary chromatic number of
the second graph, even if its fractional price is much smaller.
-/
import FracDenom.SpliceCheap

open SimpleGraph Finset
namespace FracDenom.Splice

variable {V Z : Type} {G : SimpleGraph V} {H : SimpleGraph Z}
    {n s L : ℕ}

def tensor (G : SimpleGraph V) (H : SimpleGraph Z) : SimpleGraph (V × Z) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ := fun h => G.loopless.irrefl _ h.1

theorem fst (H : SimpleGraph Z) (h : HasFold G s n) :
    HasFold (tensor G H) s n := by
  obtain ⟨A,i,hn,⟨u⟩⟩ := h
  exact ⟨A,i,hn,⟨u.pull Prod.fst (fun _ _ e => e.1)⟩⟩

theorem snd (G : SimpleGraph V) (h : HasFold H s n) :
    HasFold (tensor G H) s n := by
  obtain ⟨A,i,hn,⟨u⟩⟩ := h
  exact ⟨A,i,hn,⟨u.pull Prod.snd (fun _ _ e => e.2)⟩⟩

variable [Fintype V]

theorem project (he : Expensive H ((2^L)^Fintype.card V)) (hn : n ≤ L)
    (h : HasFold (tensor G H) s n) : HasFold G s n := by
  classical
  obtain ⟨A,i,ha,⟨u⟩⟩ := h
  have hm : Fintype.card (V → Finset A) ≤ (2^L)^Fintype.card V := by
    rw [Fintype.card_fun,Fintype.card_finset,ha]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hn) _
  obtain ⟨x,y,e,hxy⟩ := he _ hm (fun z v => u.colors (v,z))
  refine ⟨A,i,ha,⟨⟨fun v => u.colors (v,x),fun _ => u.size _,?_⟩⟩⟩
  intro v w hv
  have h' : u.colors (w,x) = u.colors (w,y) := congrFun hxy w
  rw [h']
  exact u.separate (show (tensor G H).Adj (v,x) (w,y) from ⟨hv,e⟩)

theorem preserve [Fintype Z] (G : SimpleGraph V)
    (he : Expensive H ((2^(L*Fintype.card V))^Fintype.card V)) (hs : s ≤ L) :
    foldPrice (tensor G H) s = foldPrice G s := by
  have hb := (fst H (foldPrice.has G s)).bound
  exact le_antisymm hb (project he (hb.trans ((HasFold.each G s).bound.trans
    (Nat.mul_le_mul_right _ hs))) (foldPrice.has _ _)).bound

end FracDenom.Splice
