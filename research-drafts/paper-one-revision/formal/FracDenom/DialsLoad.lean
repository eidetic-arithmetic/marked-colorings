/-
Four disjoint tags share a single address. Any four prescribed
arrays fitting in the sample can be written on these bits.
-/
import FracDenom.RadixEquation
import FracDenom.BranchChange
import FracDenom.TrialHistogram

open Finset
namespace FracDenom.Dials
open Branch Radix

variable {A : Type} {n s : ℕ}

abbrev Pad (A : Type) := Input A (Fin 4)
abbrev Tag := Fin 4

def mark (i : Tag) : Test (Pad A) := fun a => a (.inr i) = true

def clean (a : Pad A → Bool) := ∀ i j, mark i a → mark j a → i = j

theorem mark_small (i : Tag) : Local 1 (mark i : Test (Pad A)) := variable_bit _ _

theorem clean_small : Local 4 (clean : Test (Pad A)) := by
  classical
  let f := (Sum.inr : Tag → Pad A)
  refine ⟨univ.image f,card_image_le.trans (by simp [Tag]),?_⟩
  intro a b h
  have hh (i) : mark i a ↔ mark i b := by rw [mark,mark,show a _ = b _ from h (f i) (mem_image_of_mem f (mem_univ _))]
  simp only [clean,hh]

variable (G : Grid A n)

def loaded : Rule (Pad A) := fun s σ => G.Legal Tag s σ ∧ ∀ j, clean (σ j)

def loadCost (m : ℕ) := 2*Grid.halfCost 6 m + budget 6

theorem compile_load [Fintype A] : Compiles 6 (loadCost (Fintype.card A)) (loaded G) :=
  (G.check Tag (by decide)).both ((clean_small.small (by decide : 4 ≤ 6)).every)

def pack [DecidableEq A] (p : Option (Tag × Place n)) : Pad A → Bool :=
  G.write (p.elim 0 Prod.snd) (fun b => p.elim false (fun v => decide (v.1 = b)))

theorem pack_clean [DecidableEq A] (p : Option (Tag × Place n)) : clean (pack G p) := by
  cases p <;> simp [clean,mark,pack,Grid.write,Option.elim]

theorem cell_at [DecidableEq A] (p : Option (Tag × Place n)) (b : Tag) (i : Place n) :
    G.cell (mark b) i (pack G p) ↔ p = some (b,i) := by
  have hh : G.At (pack G p) (p.elim 0 Prod.snd) := G.here _ _
  rw [Grid.cell,hh.spot]
  cases p <;> simp [pack,Grid.write,mark,Option.elim,Prod.ext_iff]

theorem load (u : Tag → Place n → ℕ) (h : ∑ b, ∑ i, u b i ≤ s) :
    ∃ σ, loaded G s σ ∧ ∀ b, G.counts σ (mark b) = u b := by
  classical
  let m (i : Tag × Place n) := u i.1 i.2
  have hm : ∑ i, m i ≤ s := by simpa only [m,Fintype.sum_prod_type] using h
  obtain ⟨f,hf⟩ := exists_partial_histogram s m hm
  refine ⟨pack G ∘ f,⟨fun j => ⟨_,G.here _ _⟩,fun j => pack_clean _ _⟩,?_⟩
  intro b
  funext i
  unfold Grid.counts tally
  exact (congrArg card (filter_congr fun j _ => cell_at G (f j) b i)).trans (hf (b,i))

def pile (n t : ℕ) (i : Place n) : ℕ := if i = 0 then t else 0

theorem pile_total (n t) : ∑ i, pile n t i = t := by simp [pile]

theorem four (x y z w : Place n → ℕ)
    (h : (∑ i, x i)+(∑ i, y i)+(∑ i, z i)+(∑ i, w i) ≤ s) :
    ∃ σ, loaded G s σ ∧ G.counts σ (mark 0) = x ∧ G.counts σ (mark 1) = y ∧
      G.counts σ (mark 2) = z ∧ G.counts σ (mark 3) = w := by
  let u : Tag → Place n → ℕ := ![x,y,z,w]
  have hu : ∑ b, ∑ i, u b i ≤ s := by
    rw [Fin.sum_univ_four]
    exact h
  obtain ⟨σ,hs,hc⟩ := load G u hu
  exact ⟨σ,hs,hc 0,hc 1,hc 2,hc 3⟩

end FracDenom.Dials
