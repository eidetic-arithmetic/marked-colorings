/-
Realize the prescribed counts without scaling. Each pair of a tag
and an address contributes to exactly one histogram cell.
-/
import FracDenom.RadixProgram
import FracDenom.TrialHistogram

open Finset
namespace FracDenom.Radix.Grid
open Branch

variable {A : Type} {n s : ℕ} (G : Grid A n)

def record [DecidableEq A] (p : Bool × Place n) : Wire A → Bool :=
  G.write p.2 fun b => if b then p.1 && decide (p.2 = 0) else p.1

theorem filled [DecidableEq A] (p : Bool × Place n) : G.At (G.record p) p.2 :=
  G.here _ _

theorem x_read [DecidableEq A] (p : Bool × Place n) (i : Place n) :
    G.cell (X A) i (G.record p) ↔ p = (true,i) := by
  rw [cell,(G.filled p).spot,Prod.ext_iff]
  simp [X,record,write]

theorem y_read [DecidableEq A] (p : Bool × Place n) (i : Place n) :
    G.cell (Y A) i (G.record p) ↔ p = (false,i) := by
  rw [cell,(G.filled p).spot,Prod.ext_iff]
  simp [Y,X,record,write]

theorem display [DecidableEq A] (p : Bool × Place n) :
    G.record p (output A) = true ↔ G.cell (X A) 0 (G.record p) := by
  rw [G.x_read,Prod.ext_iff]
  simp [record,write,output]

theorem list (x y : Place n → ℕ) (h : (∑ i, x i)+(∑ i, y i) = s) :
    ∃ σ : Fin s → Wire A → Bool, G.Legal Bool s σ ∧ G.Visible s σ ∧
      G.counts σ (X A) = x ∧ G.counts σ (Y A) = y := by
  classical
  let c (p : Bool × Place n) := if p.1 then x p.2 else y p.2
  have hc : ∑ p, c p = s := by simpa [Fintype.sum_prod_type,Fintype.sum_bool,c] using h
  obtain ⟨l,hl⟩ := exists_histogram s c hc
  refine ⟨G.record ∘ l,fun i => ⟨_,G.filled _⟩,fun i => G.display _,?_,?_⟩
  · funext i
    have he : univ.filter (fun j => G.cell (X A) i ((G.record ∘ l) j)) =
        univ.filter (fun j => l j = (true,i)) := filter_congr fun _ _ => G.x_read _ _
    exact (congrArg card he).trans (hl (true,i))
  · funext i
    have he : univ.filter (fun j => G.cell (Y A) i ((G.record ∘ l) j)) =
        univ.filter (fun j => l j = (false,i)) := filter_congr fun _ _ => G.y_read _ _
    exact (congrArg card he).trans (hl (false,i))

theorem witness (hn : 1 ≤ n) : ∃ σ, G.Program (scale n) σ := by
  have he := G.solves hn
  have hs := he.total
  rw [show powers n 0 = 1 by simp [powers],mul_one] at hs
  obtain ⟨σ,hl,hv,hx,hy⟩ := G.list _ _ hs
  exact ⟨σ,hl,hv,by rw [hx,hy]; exact he⟩

end FracDenom.Radix.Grid
