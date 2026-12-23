/-
Three supports at ordinary demand. A common bound through every letter.
-/
import FracDenom.TripleLoadTwin

open Finset
namespace FracDenom.TripleLoad

open Triples OpenPaths
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}


structure Plain (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    : Prop extends Load W M F d where
  letters : W.card = 7
  none : ∑ x ∈ W, d x = 0

theorem Load.sum_deg (p : Load W M F d) :
    (∑ z ∈ W, deg M F z) = (∑ i ∈ M, (F i).card)*3 := by
  unfold deg
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun i g => sum_freq (p.full i g).sub

theorem Plain.three (p : Plain W M F d) : M.card = 3 := by
  have := p.sizes.1; rw [p.letters,p.none] at this; omega

theorem Plain.total' (p : Plain W M F d) :
    (∑ i ∈ M, (F i).card) = 35 + slack W M F d := by
  simpa [p.letters,p.none,Nat.choose] using p.total

theorem Plain.degree (p : Plain W M F d) (k : x ∈ W) :
    deg M F x = 15 + surplus W M F d x := by
  have v := (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) k).trans p.none.le
  simpa [p.letters,p.none,Nat.choose,Nat.eq_zero_of_le_zero v] using p.point k

theorem Plain.low (p : Plain W M F d) (l : S ⊆ W) (c : S.card = 4)
    (t : slack W M F d ≤ 1) : ∃ z ∈ S, deg M F z = 15 := by
  by_contra! n
  have y := sum_le_sum (s:=S) (fun x k =>
    (show 16 ≤ deg M F x by have := n x k; have := p.degree (l k); omega))
  have q := sum_le_sum (s:=W \ S) (fun x k =>
    (show 15 ≤ deg M F x by have := p.degree (mem_sdiff.mp k).1; omega))
  rw [sum_const,smul_eq_mul,c] at y
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset l,p.letters,c] at q
  have h := p.sum_deg
  rw [p.total',← sum_sdiff l] at h
  omega

theorem mid_deg (w : W.card = 7) (t : Middle W A) (h : z ∈ W) :
    freq A z = 2 ∨ freq A z = 4 ∨ freq A z = 7 ∨ freq A z = 10 := by
  obtain ⟨S,_,_,v,k⟩ := t.rare
  by_cases q : z ∈ S
  · exact .inl (v _ q)
  have := k z h q
  omega

theorem Plain.below_top (p : Plain W M F d) (k : i ∈ M) (n : ¬ Top W (F i)) :
    (F i).card ≤ 12 ∧ (12 ≤ (F i).card → Middle W (F i)) ∧
      (11 ≤ (F i).card → Middle W (F i) ∨ Third W (F i)) := by
  have w := p.letters
  rcases (p.full i k).classify p.wide with h|h|h|h
  · exact (n h).elim
  · have := h.total
    exact ⟨by omega,fun _ => h,fun _ => .inl h⟩
  · have := h.total
    exact ⟨by omega,by intro; omega,fun _ => .inr h⟩
  exact ⟨by omega,by intro; omega,by intro; omega⟩

theorem at_three {a b c : I} (n : a ≠ b) (r : a ≠ c) (m : b ≠ c) (f : I → ℕ) :
    ∑ z ∈ ({a,b,c} : Finset I), f z = f a + f b + f c := by
  rw [sum_insert (by simp [n,r]),sum_pair m,add_assoc]

theorem Plain.pick (p : Plain W M F d) (n : ∀ i ∈ M, ¬Top W (F i)) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ M = {a,b,c} ∧
      Middle W (F a) ∧ Middle W (F b) ∧ 11 ≤ (F c).card ∧
        (Middle W (F c) ∨ Third W (F c)) := by
  obtain ⟨c,h,v⟩ := exists_min_image M (fun i => (F i).card)
    (card_pos.mp (by rw [p.three]; decide))
  obtain ⟨a,b,r,y⟩ := card_eq_two.mp (show (M.erase c).card = 2 by rw [card_erase_of_mem h,p.three])
  obtain ⟨i,j⟩ := mem_erase.mp (show a ∈ M.erase c by simp [y])
  obtain ⟨s,t⟩ := mem_erase.mp (show b ∈ M.erase c by simp [y])
  have l : M = {a,b,c} := eq_of_subset_of_card_le
    (show ({a,b,c} : Finset I) ⊆ M from by simp [insert_subset_iff,j,t,h])
    (by rw [p.three,size (Triples.three j t h r i s)]) |>.symm
  have a' := p.below_top j (n _ j)
  have b' := p.below_top t (n _ t)
  have c' := p.below_top h (n _ h)
  have k := p.total'
  rw [l,at_three r i s] at k
  have := v a j
  have := v b t
  exact ⟨a,b,c,r,i,s,l,a'.2.1 (by omega),b'.2.1 (by omega),
    by omega,c'.2.2 (by omega)⟩

end FracDenom.TripleLoad
