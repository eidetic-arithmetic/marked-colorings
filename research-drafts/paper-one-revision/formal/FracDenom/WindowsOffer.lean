/-
Relabel any available three disjoint exchanges. A large window
can include additional letters from a coloring constant at all
four positions.
-/
import FracDenom.WindowsSelect

open SimpleGraph Finset
namespace FracDenom.Windows
open Palettes Rings Farey

variable {p k n t : ℕ} [NeZero p] {Ω V : Type}

def Offers (p k n t : ℕ) [NeZero p] :=
  ∀ ⦃a b x y z w : Fin n⦄ ⦃R S T : Finset (Fin n)⦄, Farey.Run t a b x y z w R S T →
    ∃ f : Fold (circle p k) (Fin n) t, f.colors 0 = insert a R ∧ f.colors 1 = insert b R ∧
      f.colors 2 = insert b S ∧ f.colors 3 = insert b T

structure Pattern (f : Fold (circle p k) Ω t) (u v : Fin 3 → Ω) : Prop where
  enter : Function.Injective v
  leave : Function.Injective u
  old : ∀ i, u i ∈ f.colors 0
  fresh : ∀ i, v i ∉ f.colors 0
  step : ∀ i : Fin 3, Change (u i) (v i) (f.colors i.val) (f.colors ((i.val:ZMod p)+1))

theorem Pattern.offers [Fintype Ω] {f : Fold (circle p k) Ω t} {u v : Fin 3 → Ω}
    (h : Pattern f u v) (hn : Fintype.card Ω = n) : Offers p k n t := by
  classical
  intro a b x y z w R S T r
  have hx : a ≠ x := fun t => r.a₀ (t.symm ▸ r.first.old)
  have hz : a ≠ z := fun t => r.a₀ (t.symm ▸ r.out)
  have hxz : x ≠ z := fun t => r.first.lost (t.symm ▸ r.next.old)
  have hyw : y ≠ w := fun t => r.next.fresh (t ▸ r.first.used)
  obtain ⟨e,h₀,ho,hi⟩ := arrange (hn.trans (Fintype.card_fin _).symm)
    (show (f.colors 0).card = (insert a R).card by
      rw [card_insert_of_notMem r.a₀,r.size,f.size]) h.leave (distinct hx hz hxz)
    h.enter (distinct r.yb.symm r.wb.symm hyw) h.old
    (by intro i; fin_cases i <;> simp [r.first.old,r.out]) h.fresh
    (by intro i; fin_cases i <;> simp [r.ne.symm,r.b₀,r.ya,r.first.fresh,r.wa,r.new])
  let g := f.relabel e
  have hh (i : Fin 3) : Change (![a,x,z] i) (![b,y,w] i)
      (g.colors i.val) (g.colors ((i.val:ZMod p)+1)) := by
    rw [← ho,← hi]
    exact moved e (h.step i)
  have h₁ := hh 0
  have h₂ := hh 1
  have h₃ := hh 2
  norm_num at h₁ h₂ h₃
  change g.colors 0 = _ at h₀
  rw [h₀] at h₁
  have h1 := h₁.unique (exchange r.ne r.a₀ r.b₀)
  rw [h1] at h₂
  have h2 := h₂.unique (under r.first r.b₀ r.yb)
  rw [h2] at h₃
  have hb : b ∉ S := by simp [r.first.entry,r.yb.symm,r.b₀]
  exact ⟨g,h₀,h1,h2,h₃.unique (under r.next hb r.wb)⟩

end FracDenom.Windows
