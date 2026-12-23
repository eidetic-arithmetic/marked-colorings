/-
A single pool per coordinate, shared between all labels. Each
visible bit is at a fixed position, independent of the label.
-/
import FracDenom.TrayBox
import FracDenom.TrayChoice

open Finset
namespace FracDenom.Tray
open Branch Dials Base3
noncomputable section
open Classical

variable {I J X : Type} {a b t s m n : ℕ} {B : I → Box J}

abbrev Pool (J : Type) (a b : ℕ) := (Bool × Fin b) ⊕ (J × Option (Fin a))

def x (k : Fin b) : Pool J a b := .inl (false,k)
def y (k : Fin b) : Pool J a b := .inl (true,k)
def out (j : J) : Pool J a b := .inr (j,none)

theorem out_injective : Function.Injective (out : J → Pool J a b) := by
  intro i j h; simpa [out] using h

theorem slot [Fintype X] (w : X) (h : Fintype.card X ≤ a) :
    ∃ e : X ↪ Option (Fin a), e w = none := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Option (Fin a)) by simp; omega)
  let e := Equiv.swap (f w) none
  exact ⟨f.trans e.toEmbedding,by simp [e]⟩

structure Plan (B : I → Box J) (a b t : ℕ) where
  addr : I ↪ Fin b × Fin b
  K : ∀ i j, Code 6 ((B i).column j)
  slot : ∀ i j, (K i j).X ↪ Option (Fin a)
  show_out : ∀ i j, slot i j (K i j).output = none
  fee : ∀ i j, (K i j).cost ≤ t

theorem plan [Fintype I] (B : I → Box J) (he : m*m = n+1)
    (hb : Fintype.card I ≤ b*b) (hc : ∀ i, 24*forcingSize (B i).scale ≤ (↑(n+1:ℕ):ℝ)) :
    Nonempty (Plan B (67*m) b (38000*(n+1))) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin b × Fin b) by simpa)
  have h (i j) : ∃ K : Code 6 ((B i).column j), K.bits ≤ 67*m ∧ K.cost ≤ 38000*(n+1) :=
    interval (B i).pos ((B i).order j |>.trans ((B i).cap j)) ((B i).cap j) he (hc i)
  choose K hk ht using h
  choose e he using fun i j => slot (K i j).output (hk i j)
  exact ⟨f,K,e,he,ht⟩

namespace Plan

variable (P : Plan B a b t)

def pass (i : I) : Test (Pool J a b) := address x y P.addr i

def place (i : I) (j : J) (v : (P.K i j).X) : Pool J a b := .inr (j,P.slot i j v)

def check (i : I) (j : J) : Rule (Pool J a b) :=
  select (x (P.addr i).1) (y (P.addr i).2) (P.place i j) (P.K i j).book

def rule : Rule (Pool J a b) := fun s σ => assigned x y P.addr s σ ∧ ∀ i j, P.check i j s σ

def cost (b k d t : ℕ) := addressCost b k + k*(d*(7*t))

theorem compile [Fintype I] [Fintype J] :
    Compiles 8 (cost b (Fintype.card I) (Fintype.card J) t) P.rule := by
  have hh (i j) : Compiles 8 (7*t) (P.check i j) :=
    (compile_select _ _ _ (P.K i j).small).weaken le_rfl (Nat.mul_le_mul_left _ (P.fee i j))
  exact (compile_addresses x y P.addr).both
    (Compiles.group (Q := fun i s σ => ∀ j, P.check i j s σ) fun i =>
      Compiles.group (Q := P.check i) (hh i))

theorem expose (i j) : P.place i j (P.K i j).output = out j := by
  rw [place,P.show_out]; rfl

end Plan
end
end FracDenom.Tray
