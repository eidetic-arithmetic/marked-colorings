/-
Pair the available names. Swap a prescribed number of choices
at each step. On a flexible vector one distinguished choice can
follow a route with different ends.
-/
import FracDenom.ParityWalk

open Finset
namespace FracDenom.Parity
variable {j s u : ℕ} {z : Fin j → ℕ} {S T : AddSubmonoid ℕ}

def table (S T : AddSubmonoid ℕ) (s : ℕ) (z : Fin j → ℕ) :=
  (∀ i, z i ≤ s) ∧ s ∈ S ∧ (s ∈ T ∨ Flexible s z)

abbrev Choices (s j : ℕ) := Fin (j+1) → Fin s → Bool

def count (p : Choices s j) (i : Fin j) :=
  (univ.filter fun a => p i.castSucc a ≠ p i.succ a).card

def ends (p : Choices s j) :=
  (univ.filter fun a => p 0 a ≠ p (Fin.last j) a).card

lemma ends_le (p : Choices s j) : ends p ≤ s :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem choose_row (a : Fin s) (hu : u ≤ s) {P : Prop} (hy : u = 0 → ¬ P) (hn : u = s → P) :
    ∃ D : Finset (Fin s), D.card = u ∧ (a ∈ D ↔ P) := by
  by_cases h : P
  · obtain ⟨D,hD,_,he⟩ := exists_subsuperset_card_eq (subset_univ {a})
      (show ({a} : Finset (Fin s)).card ≤ u by
        rw [card_singleton]; exact Nat.pos_of_ne_zero (fun e => hy e h))
      (by simpa using hu)
    exact ⟨D,he,iff_of_true (hD (mem_singleton_self a)) h⟩
  · have hb : u ≤ (univ.erase a).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      have := mt hn h
      omega
    obtain ⟨D,hD,he⟩ := exists_subset_card_eq hb
    exact ⟨D,he,iff_of_false (fun e => notMem_erase _ _ (hD e)) h⟩

def swaps (D : Fin j → Finset (Fin s)) : Choices s j :=
  Fin.induction (fun _ => false)
    fun i f a => if a ∈ D i then !(f a) else f a

theorem change_at (D : Fin j → Finset (Fin s)) (i : Fin j) (a : Fin s) :
    swaps D i.castSucc a ≠ swaps D i.succ a ↔ a ∈ D i := by
  have he : swaps D i.succ a =
      if a ∈ D i then !(swaps D i.castSucc a) else swaps D i.castSucc a := by
    simp only [swaps,Fin.induction_succ]
  rw [he]
  split <;> simp_all

theorem reads (D : Fin j → Finset (Fin s)) (i : Fin j) : count (swaps D) i = (D i).card := by
  simp only [count,change_at,filter_mem_eq_inter,univ_inter]

theorem write (hz : ∀ i, z i ≤ s) : ∃ p : Choices s j, count p = z := by
  choose D _ he using fun i => exists_subset_card_eq
    (show z i ≤ (univ : Finset (Fin s)).card by simpa using hz i)
  exact ⟨swaps D,funext fun i => (reads D i).trans (he i)⟩

theorem varied (hs : 0 < s) (hz : ∀ i, z i ≤ s) (h : Flexible s z) :
    ∃ p : Choices s j, count p = z ∧ ends p ≠ 0 := by
  obtain ⟨q,hq,he⟩ := route hs h
  let a : Fin s := ⟨0,hs⟩
  choose D hd hu using fun i => choose_row (P := q i.castSucc ≠ q i.succ) a (hz i)
    (fun hi => not_not.mpr ((he i).1 hi)) (he i).2
  refine ⟨swaps D,funext fun i => (reads D i).trans (hd i),?_⟩
  have hh : steps (fun k => swaps D k a) = steps q := by
    ext i
    simp only [steps,mem_filter,change_at,hu]
  have hx := (walk (fun k => swaps D k a)).mpr (by rw [hh]; exact (walk q).mp hq)
  exact (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩⟩).ne'

theorem match_ends (h : table S T s z) :
    ∃ p : Choices s j, count p = z ∧ scalar S T s (ends p) := by
  rcases h with ⟨hz,he,h|h⟩
  · obtain ⟨p,hp⟩ := write hz
    exact ⟨p,hp,ends_le _,he,fun _ => h⟩
  by_cases hs : s = 0
  · obtain ⟨p,hp⟩ := write hz
    exact ⟨p,hp,ends_le _,he,fun _ => hs.symm ▸ T.zero_mem⟩
  obtain ⟨p,hp,hn⟩ := varied (Nat.pos_of_ne_zero hs) hz h
  exact ⟨p,hp,ends_le _,he,fun eq => (hn eq).elim⟩

end FracDenom.Parity
