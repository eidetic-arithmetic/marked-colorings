/-
The digit table and both transforms use only local comparisons.
Disjoint tags justify every addition of event counts.
-/
import FracDenom.DialsLoad
import FracDenom.DialsTransform

namespace FracDenom.Dials
open Branch Radix

variable {A : Type} {n s c : ℕ} {σ : Fin s → Pad A → Bool}

theorem clean.ne {a : Pad A → Bool} (h : clean a) {i j : Tag} (hne : i ≠ j) :
    mark i a → ¬ mark j a := fun hi hj => hne (h _ _ hi hj)

theorem cell_small (G : Grid A n) (b : Tag) (i : Place n) :
    Local 3 (G.cell (mark b) i) := G.local_cell (mark_small _) _

noncomputable def read (G : Grid A n) (σ : Fin s → Pad A → Bool) (b : Tag) := G.counts σ (mark b)

noncomputable def unit (σ : Fin s → Pad A → Bool) := tally σ (mark 3)

def first (G : Grid A n) (c : ℕ) : Rule (Pad A) := fun s σ =>
  loaded G s σ ∧ Front G c (unit σ) (read G σ 0) (read G σ 1) (read G σ 2)

variable (G : Grid A n)

def add (i : Fin n) : Rule (Pad A) := fun _ σ =>
  tally σ (G.cell (mark 2) i.succ) =
    tally σ (fun a => G.cell (mark 2) i.castSucc a ∨ mark 3 a)

def rise (c : ℕ) (i : Fin n) : Rule (Pad A) := fun _ σ =>
  tally σ (fun a => G.plus (mark 1) i.castSucc a ∨ G.cell (mark 2) (index n c i) a) =
    tally σ (fun a => G.minus (mark 1) i.castSucc a ∨ G.cell (mark 0) i.succ a)

def mirror (i : Place n) := G.equal (mark 0) (G.cell (mark 1) i) i

theorem add_ok (i : Fin n) : Compiles 6 (2*budget 6) (add G i) :=
  ((cell_small G 2 i.succ).small (by decide : 3 ≤ 6)).equal
    (((cell_small G 2 i.castSucc).or (mark_small 3)).small (by decide))

theorem rise_ok (c : ℕ) (i : Fin n) : Compiles 6 (2*budget 6) (rise G c i) :=
  ((G.local_plus (mark_small 1) _).or (cell_small G 2 _)).equal
    ((G.local_minus (mark_small 1) _).or (cell_small G 0 _))

theorem mirror_ok (i : Place n) : Compiles 6 (2*budget 6) (mirror G i) :=
  G.compile_row (mark_small 0) (cell_small G 1 _) (by decide) _

variable {G}

theorem add_iff (h : loaded G s σ) (i : Fin n) :
    add G i s σ ↔ read G σ 2 i.succ = read G σ 2 i.castSucc + unit σ := by
  unfold add
  rw [tally_or σ _ _ (fun j hj => (h.2 j).ne (by decide) hj.1)]
  rfl

theorem rise_iff (h : loaded G s σ) (i : Fin n) :
    rise G c i s σ ↔ G.transform (fun j => ↑(read G σ 1 j)) i.castSucc +
      (read G σ 2 (index n c i) : ℤ) = read G σ 0 i.succ := by
  unfold rise
  rw [tally_or σ _ _ (fun j h₁ h₂ => (h.2 j).ne (by decide) h₁.1 h₂.1),
    tally_or σ _ _ (fun j h₁ h₂ => (h.2 j).ne (by decide) h₁.1 h₂.1)]
  unfold read
  rw [← Grid.difference h.1]
  unfold Grid.counts
  omega

theorem mirror_iff (h : loaded G s σ) (i : Place n) :
    mirror G i s σ ↔ G.transform (fun j => ↑(read G σ 0 j)) i = read G σ 1 i :=
  Grid.equal_iff h.1 _ _ (fun j hj => (h.2 j).ne (by decide) hj.1) _

end FracDenom.Dials
