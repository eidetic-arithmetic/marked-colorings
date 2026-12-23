/-
A star with one arm of length 2l+1, and optional unmarked
leaves. At one spare symbol all the marked leaves together
can have empty intersection at fold s+l.
-/
import FracDenom.ExcessAtom

open Finset SimpleGraph
namespace FracDenom.Excess.Star
open Tables Tables.Across

variable {s l t k : ℕ}

abbrev V (l t : ℕ) := Fin t ⊕ Fin (2*l+2)
abbrev Colors (s l : ℕ) := (Fin s ⊕ Fin (l+1)) ⊕ Fin (s+l)

def root (l t : ℕ) : V l t := .inr 0
def tip (l t : ℕ) : V l t := .inr (Fin.last _)

def side : V l t → Bool
  | .inl _ => true
  | .inr i => decide (i.val%2 = 1)

def adj : V l t → V l t → Prop
  | .inl _,.inl _ => False
  | .inr i,.inr j => (pathGraph _).Adj i j
  | .inr i,.inl _ => i = 0
  | .inl _,.inr i => i = 0

def graph (l t : ℕ) : SimpleGraph (V l t) where
  Adj := adj
  symm := ⟨by rintro (i|i) (j|j) h <;> first | exact h | exact Adj.symm h⟩
  loopless := ⟨by rintro (i|i) <;> simp [adj]⟩

theorem connected (l t : ℕ) : (graph l t).Connected := by
  let f : pathGraph (2*l+2) →g graph l t := ⟨Sum.inr,fun h => h⟩
  have h : ∀ x, (graph l t).Reachable (root l t) x := by
    rintro (i|i)
    · exact Adj.reachable (show (graph l t).Adj (root l t) (.inl i) from rfl)
    exact (preconnected_pathGraph _ 0 i).map f
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

theorem bipartite (l t : ℕ) : Alternates (graph l t) side := by
  rintro (i|i) (j|j) h
  · exact (show False from h).elim
  · obtain rfl := (show j = 0 from h)
    simp [side]
  · obtain rfl := (show i = 0 from h)
    simp [side]
  change (pathGraph _).Adj i j at h
  rw [pathGraph_adj] at h
  simp [side]
  omega

theorem palette (s l : ℕ) : Fintype.card (Colors s l) = 2*(s+l)+1 := by
  simp [Colors]; omega

def center (s l : ℕ) : Finset (Colors s l) := Finset.disjSum ∅ univ
def omitAt (s l : ℕ) (i : Fin t) : Fin s ⊕ Fin (l+1) :=
  if h : i.val < s then .inl ⟨i.val,h⟩ else .inr 0

def short (s l : ℕ) (i : Fin t) : Finset (Colors s l) :=
  (univ.erase (omitAt s l i)).disjSum ∅

def last (s l : ℕ) (A : Finset (Fin (s+l))) : Finset (Colors s l) :=
  (univ.disjSum ∅).disjSum A

theorem short_size (s l : ℕ) (i : Fin t) : (short s l i).card = s+l := by
  simp [short,card_erase_of_mem]

theorem apart (s l : ℕ) (i : Fin t) : Disjoint (center s l) (short s l i) := by
  rw [Finset.disjoint_left]
  rintro (x|x) hx hy <;> simp [center,short] at hx hy

theorem paint (s l t : ℕ) :
    ∃ F : Fold (graph l t) (Colors s l) (s+l),
      (∀ i, F.colors (.inl i) = short s l i) ∧
      ∃ A, F.colors (tip l t) = last s l A := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show l ≤ (univ : Finset (Fin (s+l))).card by simp)
  have hc : (center s l).card = s+l := by simp [center]
  have hl : (last s l A).card = s+l := by simp [last,ha]
  have hu : (center s l ∩ last s l A).card ≤ l*1 := by
    have he : center s l ∩ last s l A = Finset.disjSum ∅ A := by
      ext (x|x) <;> simp [center,last]
    simp [he,ha]
  obtain ⟨f,hf,he,hs,hd⟩ :=
    Ladder.line_data (Ladder.odd_line (palette s l) hc hl hu) hc
  let X : V l t → Finset (Colors s l) := Sum.elim (short s l) (fun j => f j.val)
  have hl (i j : Fin (2*l+2)) (h : i.val+1 = j.val) : Disjoint (f i.val) (f j.val) := by
    rw [← h]
    exact hd _ (by omega)
  have hx (i : V l t) : (X i).card = s+l := by
    cases i with
    | inl i => exact short_size ..
    | inr j => exact hs j.val (by omega)
  have hd' : ∀ ⦃i j⦄, (graph l t).Adj i j → Disjoint (X i) (X j) := by
    rintro (i|i) (j|j) h
    · exact (show False from h).elim
    · obtain rfl := (show j = 0 from h)
      simpa [X,hf] using (apart s l i).symm
    · obtain rfl := (show i = 0 from h)
      simpa [X,hf] using apart s l j
    change (pathGraph _).Adj i j at h
    exact (pathGraph_adj.mp h).elim (hl i j) (fun e => (hl j i e).symm)
  exact ⟨⟨X,hx,hd'⟩,fun _ => rfl,A,he⟩

end FracDenom.Excess.Star
