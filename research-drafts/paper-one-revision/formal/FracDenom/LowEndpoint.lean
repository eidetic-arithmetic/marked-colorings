/-
At exactly twice the fold there is no freedom to choose the
second list once the first has been chosen, even across a very
long path. Universality itself forces strictness.
-/
import FracDenom.LowMatching
import FracDenom.TwoPrice

open SimpleGraph Finset
namespace FracDenom.Low
open Diagram Swing Interpolation

variable {V : Type} {G : SimpleGraph V} {x y : V} {n s : ℕ}
    {f : ℕ → ℕ} {E : Finset ℕ}

theorem complement (h : n = 2*s) (u : Fold G (Fin n) s) (e : G.Adj x y) :
    u.colors y = (u.colors x)ᶜ := by
  refine eq_of_subset_of_card_le (fun c he => mem_compl.mpr fun hx =>
    disjoint_left.mp (u.separate e) hx he) ?_
  rw [card_compl,Fintype.card_fin,u.size,u.size]
  omega

theorem determined (h : n = 2*s) {u v : Fold G (Fin n) s}
    (w : G.Walk x y) (he : u.colors x = v.colors x) : u.colors y = v.colors y := by
  induction w with
  | nil => exact he
  | cons e _ ih =>
    apply ih
    rw [complement h _ e,complement h v e,he]

theorem necessary_room (h : Universal f E) (s : ℕ) : 2*s ≤ f s := by
  let R : Policy f Empty Unit := fun _ _ _ => True
  have hu := (h Empty Unit R).mpr
    (fun _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩)
  obtain ⟨_,C,_,_,_,u⟩ := hu
  obtain ⟨V,i,G,a,_,q⟩ := u C le_rfl
  have he : (Diagram.select G (keys a) univ).Adj
      (a (.inr ((),false))) (a (.inr ((),true))) := by
    exact Or.inr ⟨(),mem_univ _,(edge_adj ..).mpr
      ⟨Or.inl ⟨rfl,rfl⟩,q.base.inject.ne (by simp)⟩⟩
  exact Two.edge_lower he (((q.report univ).fits s).mpr ⟨Empty.elim,fun _ => trivial⟩)

theorem necessary_strict (h : Universal f E) (s : ℕ) (hs : 0 < s) : 2*s < f s := by
  let R : Policy f Bool Empty := fun _ _ _ => True
  have hu := (h Bool Empty R).mpr
    (fun _ _ => ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩)
  obtain ⟨_,C,_,_,_,u⟩ := hu
  obtain ⟨V,i,G,a,_,q⟩ := u C le_rfl
  have hn := necessary_room h s
  refine hn.lt_of_ne (fun e => ?_)
  obtain ⟨X⟩ := palette_nonempty (show s ≤ f s by omega)
  obtain ⟨Y,hy,_⟩ := nearby hn (near_self X)
  obtain ⟨v,hv⟩ := ((q.report ∅).budget s (fun _ => X)).mpr (fun _ => trivial)
  obtain ⟨w,hw⟩ := ((q.report ∅).budget s (marks X Y)).mpr (fun _ => trivial)
  obtain ⟨z⟩ := (q.geometry ∅).connected (a (.inl false)) (a (.inl true))
  have ha : X.val = Y.val := (hv true).symm.trans
    ((determined e.symm (u := v) (v := w) z ((hv false).trans (hw false).symm)).trans (hw true))
  obtain ⟨c,hc⟩ := card_pos.mp (hs.trans_eq X.property.symm)
  exact disjoint_left.mp hy (ha ▸ hc) hc

end FracDenom.Low
