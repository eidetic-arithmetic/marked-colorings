/-
The loss from disjoint pairs adds, so only four or five positions can fail first.
-/
import FracDenom.MergerMinor

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


omit [Fintype I] [Fintype X] in
theorem pair_rest (hx : x ∈ P) (hy : y ∈ P) (d : x ≠ y) :
    Disjoint {x,y} (others P x y) ∧ {x,y} ∪ others P x y = P ∧
      (others P x y).card+2 = P.card := by
  refine ⟨?_,?_,?_⟩
  · rw [disjoint_insert_left,disjoint_singleton_left]
    simp
  · rw [pair_comm x y,insert_union,singleton_union,reconstruct hx hy d]
  unfold others
  rw [card_erase_of_mem (mem_erase.mpr ⟨d,hx⟩),card_erase_of_mem hy]
  have : 1 < P.card := one_lt_card.mpr ⟨x,hx,y,hy,d⟩
  omega

theorem Bad.cost (p : Bad U t F f) (n : ℕ) (h : P ⊆ U) (hc : 2*n ≤ P.card) :
    face F f P + n ≤ bill F f P := by
  induction n generalizing P with
  | zero => simpa using p.bound f P
  | succ n ih =>
    obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp (show 1 < P.card by omega)
    obtain ⟨hd,he,hc'⟩ := pair_rest hx hy d
    have sub : others P x y ⊆ U := fun _ hz => h (mem_others.mp hz).2.2
    have hl := ih sub (by omega)
    have hs := (p.step f hd).1
    rw [he] at hs
    have hv := (p.tight (h hx) (h hy) d).2
    have he' : bill F f P = one F x f + one F y f + bill F f (others P x y) :=
      peel_sum (fun z => one F z f) hx hy d
    omega

omit [Fintype X] in
theorem System.small (p : System U t F) (f : Frame X I) (h : P.card ≤ 1) :
    bill F f P = face F f P := by
  by_cases hp : P.Nonempty
  · obtain ⟨x,rfl⟩ := card_eq_one.mp (le_antisymm h (card_pos.mpr hp))
    simp [bill,one]
  rw [not_nonempty_iff_eq_empty.mp hp,p.blank]
  simp [bill]

theorem Bad.sizes (p : Bad U t F f) : U.card = 4 ∨ U.card = 5 := by
  have hl := p.large
  by_cases h : U.card ≤ 1
  · rw [p.trivial_bound f h] at hl
    omega
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp (lt_of_not_ge h)
  obtain ⟨he,hv⟩ := p.tight hx hy d
  by_cases hc : 6 ≤ U.card
  · have := p.cost 3 (Subset.refl U) hc
    rw [p.full f (Subset.refl U)] at this
    omega
  obtain ⟨hd,hp,hk⟩ := pair_rest hx hy d
  by_cases h' : (others U x y).card ≤ 1
  · have hb : bill F f U = one F x f + one F y f + bill F f (others U x y) :=
      peel_sum (fun z => one F z f) hx hy d
    rw [p.small f h'] at hb
    have := p.rest_sum f hd hp
    omega
  omega

end FracDenom.Merger
