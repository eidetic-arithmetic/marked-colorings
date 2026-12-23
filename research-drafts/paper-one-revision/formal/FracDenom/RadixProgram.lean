/-
A single extra bit labels the two registers. A second extra bit
displays the least power. All observations have bounded support.
-/
import FracDenom.RadixEquation

open Finset
namespace FracDenom.Radix
open Branch

variable {A : Type} {n s : ℕ}

abbrev Wire (A : Type) := Input A Bool

def output (A : Type) : Wire A := .inr true
def X (A : Type) : Test (Wire A) := fun a => a (.inr false) = true
def Y (A : Type) : Test (Wire A) := fun a => ¬ X A a

theorem x_bit (A : Type) : Local 1 (X A) := variable_bit _ _
theorem y_bit (A : Type) : Local 1 (Y A) := (x_bit A).not

def cost (m n : ℕ) :=
  Grid.halfCost 6 m * 2 + (budget 6+((n+1)*(2*budget 6)+n*(2*budget 6)))

namespace Grid

variable (G : Grid A n)

def Visible : Rule (Wire A) := fun _ σ => ∀ x, σ x (output A) = true ↔ G.cell (X A) 0 (σ x)

def Program : Rule (Wire A) := fun s σ =>
  G.Legal Bool s σ ∧ G.Visible s σ ∧ G.Solves (G.counts σ (X A)) (G.counts σ (Y A))

def rows : Rule (Wire A) := fun s σ =>
  (∀ i, G.equal (X A) (G.cell (Y A) i) i s σ) ∧
    ∀ i : Fin n, G.equal (Y A) (G.cell (X A) i.succ) i.castSucc s σ

theorem rows_iff (σ : Fin s → Wire A → Bool) (h : G.Legal Bool s σ) :
    G.rows s σ ↔ G.Solves (G.counts σ (X A)) (G.counts σ (Y A)) := by
  have e (i) := equal_iff h (X A) (G.cell (Y A) i) (fun _ ht => ht.1) i
  have f (i : Fin n) := equal_iff h (Y A) (G.cell (X A) i.succ)
    (fun _ ht hy => hy ht.1) i.castSucc
  exact ⟨fun ⟨a,b⟩ => ⟨fun i => (e i).mp (a i),fun i => (f i).mp (b i)⟩,
    fun h => ⟨fun i => (e i).mpr (h.first i),fun i => (f i).mpr (h.next i)⟩⟩

theorem compile_rows :
    Compiles 6 ((n+1)*(2*budget 6)+n*(2*budget 6)) G.rows := by
  have hc := Compiles.group (d := 6) (Q := fun i => G.equal (X A) (G.cell (Y A) i) i)
    (fun i => G.compile_row (x_bit A) (G.local_cell (y_bit A) _) (by decide) i)
  have hd := Compiles.group (d := 6) (Q := fun i : Fin n =>
    G.equal (Y A) (G.cell (X A) i.succ) i.castSucc)
    (fun i => G.compile_row (y_bit A) (G.local_cell (x_bit A) _) (by decide) i.castSucc)
  simpa only [Place,Fintype.card_fin] using! hc.both hd

theorem compile [Fintype A] : Compiles 6 (cost (Fintype.card A) n) G.Program := by
  have h₁ := G.check Bool (by decide : 2 ≤ 6)
  have h₂ : Compiles 6 (budget 6) G.Visible :=
    (((variable_bit (output A) true).iff (G.local_cell (x_bit A) 0)).small (by decide)).every
  rw [cost,mul_comm _ 2]
  refine (h₁.both (h₂.both G.compile_rows)).iff ?_
  intro s σ
  exact and_congr_right fun h => and_congr_right fun _ => G.rows_iff σ h

variable {G} {σ : Fin s → Wire A → Bool}

theorem marked (h : G.Program s σ) :
    scale n*(univ.filter fun x => σ x (output A) = true).card = s := by
  classical
  have h0 : (univ.filter fun x => σ x (output A) = true).card = G.counts σ (X A) 0 := by
    unfold counts tally
    exact congrArg Finset.card (filter_congr fun x _ => h.2.1 x)
  rw [h0,← h.2.2.total,split_sum h.1,split_sum h.1]
  exact tally_not σ (X A)

end Grid
end FracDenom.Radix
