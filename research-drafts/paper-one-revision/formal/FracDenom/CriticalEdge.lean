/-
Single-edge extraction at a specified fold. We can keep a
spanning tree throughout, as long as the budget allows two
whole lists. The other folds need no minimization.
-/
import FracDenom.ChangesLower
import FracDenom.SelectPrice
import FracDenom.GirthPorts
import FracDenom.PasteControls

open SimpleGraph Finset
namespace FracDenom.Critical
open Girth Swing

variable {V : Type} {G H : SimpleGraph V} {x y : V} {s n k g : ℕ}

theorem restrict_fold (h : G ≤ H) (hf : HasFold H s n) : HasFold G s n := by
  obtain ⟨Ω,i,he,⟨f⟩⟩ := hf
  exact ⟨Ω,i,he,⟨f.pull id (fun _ _ e => h e)⟩⟩

theorem arbitrary (hd : x ≠ y) (hm : ¬G.Adj x y) (h : HasFold G s n)
    (hb : n+s ≤ k) (z : ℕ) (hz : z ≤ s) : pairCount G x y s k z := by
  classical
  obtain ⟨Ω,i,he,⟨f⟩⟩ := h
  have hu : pairCount G x y s n (f.joint x y) :=
    ⟨Ω,i,inferInstance,f,he,fun _ => rfl⟩
  have := f.joint_le x y
  exact Occurs.pad (Changes.move (k := s) hd hm hu hz (by omega) (by omega)) hb

theorem two (h : G.IsTree) (s : ℕ) : HasFold G s (2*s) := by
  obtain ⟨f⟩ := h.colorable_two
  have h1 : HasFold G 1 2 := ⟨Fin 2,inferInstance,Fintype.card_fin _,⟨⟨fun v => {f v},
    fun _ => card_singleton _,fun _ _ he => disjoint_singleton.mpr (f.valid he)⟩⟩⟩
  simpa [mul_comm] using h1.mul s

theorem extract [Fintype V] (hc : H.Connected) (hl : 2*s ≤ n) (hu : n < foldPrice H s) :
    ∃ (G : SimpleGraph V) (x y : V), G.Connected ∧ x ≠ y ∧ ¬G.Adj x y ∧
      G ⊔ edge x y ≤ H ∧ HasFold G s n ∧ ¬ HasFold (G ⊔ edge x y) s n := by
  classical
  obtain ⟨T,ht,he⟩ := hc.exists_isTree_le
  let A : Set (SimpleGraph V) := {G | T ≤ G ∧ G ≤ H ∧ HasFold G s n}
  have ha : A.Nonempty := ⟨T,le_rfl,ht,(two he s).pad hl⟩
  obtain ⟨G,⟨htg,hg,hf⟩,hmax⟩ := (Set.toFinite A).exists_maximal ha
  have : ¬H ≤ G := fun h => hu.not_ge (restrict_fold h hf).bound
  obtain ⟨x,y,e,en⟩ : ∃ x y, H.Adj x y ∧ ¬G.Adj x y := by
    by_contra! hn
    exact this (fun _ _ h => hn _ _ h)
  have hj : G ⊔ edge x y ≤ H := sup_le hg ((edge_le_iff _).mpr (Or.inr e))
  refine ⟨G,x,y,he.connected.mono htg,e.ne,en,hj,hf,fun h => en ?_⟩
  have hk : G ⊔ edge x y ∈ A := ⟨htg.trans le_sup_left,hj,h⟩
  exact hmax hk le_sup_left
    (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,e.ne⟩))

end FracDenom.Critical
