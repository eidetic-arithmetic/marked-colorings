/-
The one-position and two-position exchanges lift to any product.
-/
import FracDenom.ProductBridge

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I : Type} [Nonempty I] {p k : ℕ} [NeZero p] {P : I → Layer p k} {i : I}
    {a b : Letter (P i)} {u u' v v' : Point P}

def Exact (D : Layer p k) := p*D.s = k*D.n

section
variable [DecidableEq I] {r : Chart P} {x : ZMod p}
    {c d : Fold (circle p k) (Letter (P i)) (P i).s}

theorem diagonal_replace (hr : diagonal r x = u) (he : c.colors x = (v i).val)
    (ha : ∀ j, j ≠ i → u j = v j) : diagonal (Function.update r i c) x = v := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Subtype.ext
    change (Function.update r i c i).colors x = _
    rw [Function.update_self]; exact he
  rw [← ha j hj,← hr]
  apply Subtype.ext
  change (Function.update r i c j).colors x = (r j).colors x
  rw [Function.update_of_ne hj]

theorem diagonal_same (he : c.colors x = d.colors x) (r : Chart P) :
    diagonal (Function.update r i c) x = diagonal (Function.update r i d) x := by
  funext j
  apply Subtype.ext
  change (Function.update r i c j).colors x = (Function.update r i d j).colors x
  by_cases hj : j = i
  · subst j; simpa only [Function.update_self] using he
  rw [Function.update_of_ne hj,Function.update_of_ne hj]

end

variable (h : Ratio p k)
include h

theorem Move.one (e : Move i a b u u') (hn : ¬ Exact (P i)) :
    ∃ r d : Chart P, diagonal r 0 = u ∧ diagonal d 0 = u' ∧
      ∀ j : ZMod p, j ≠ 0 → diagonal r j = diagonal d j := by
  classical
  have hl : p*(P i).s < k*Fintype.card (Letter (P i)) := by
    rw [Fintype.card_fin]; exact (P i).lower.lt_of_ne hn
  obtain ⟨c,d,hc,hd,he⟩ := loose h (P i).pos hl e.here (u i).property (u' i).property
  obtain ⟨r,hr⟩ := through h u
  exact ⟨_,_,diagonal_replace hr hc (fun _ _ => rfl),diagonal_replace hr hd e.away,
    fun j hj => diagonal_same (he j hj) r⟩

theorem Move.two (e : Move i a b u u') (f : Move i a b v v')
    (hn : Exact (P i)) (hd : Apart P u v') :
    ∃ r d : Chart P, diagonal r 0 = u ∧ diagonal d 0 = u' ∧
      diagonal r ↑k = v' ∧ diagonal d ↑k = v ∧
      ∀ j : ZMod p, j ≠ 0 → j ≠ k → diagonal r j = diagonal d j := by
  classical
  have hl : p*(P i).s = k*Fintype.card (Letter (P i)) := by rw [Fintype.card_fin]; exact hn
  obtain ⟨c,d,hc,hc',hd',hd'',he⟩ := balanced h (P i).pos hl
    (u i).property (v' i).property (hd i) e.here f.flip.here
  obtain ⟨r,hr,hr'⟩ := double h hd
  exact ⟨_,_,diagonal_replace hr hc (fun _ _ => rfl),diagonal_replace hr hd' e.away,
    diagonal_replace hr' hc' (fun _ _ => rfl),diagonal_replace hr' hd'' f.flip.away,
    fun j hj hk => diagonal_same (he j hj hk) r⟩

end FracDenom.Palettes
