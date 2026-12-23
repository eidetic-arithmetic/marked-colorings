/-
Equality of all cross-independent rows at the critical average.
-/
import FracDenom.ClockCross

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}
variable {R : Site h → Finset (Site m)} {r : ℕ}

theorem same_row (hm : 0 < m) (hk : ∀ i, Ban (R i) (R (i+h))) (hs : ∀ i, Split (R i))
    (ht : (∑ i, (R i).card) = period h*m) :
    ∃ x, ∀ i y, y ∈ R i ↔ x ∈ Rings.arc m y := by
  have he : ∀ i, (R i).card + (R (i+h)).card = 2*m := by
    have hv : (∑ i : Site h, (R (i+h)).card) = ∑ i, (R i).card :=
      Fintype.sum_equiv (Equiv.addRight (h:Site h)) _ _ (fun _ => rfl)
    have hl := sum_eq_sum_iff_of_le (s := univ) (fun i _ => (hk i).bound (hs i))
    have hh : ∑ i, ((R i).card + (R (i+h)).card) = ∑ _i : Site h, 2*m := by
      rw [sum_add_distrib,hv,ht,sum_const,card_univ,ZMod.card,smul_eq_mul]; ring
    exact fun i => hl.mp hh i (mem_univ _)
  have hv (i : Site h) : R i = R (i+1) := by
    have hu := (hk (i+1)).symm.unique (hk (i+1+h)) (hs (i+1+h))
      ((add_comm ..).trans (he _)) (he _)
    rwa [show i+1+h+h = i from by linear_combination twice h,eq_comm] at hu
  have hh (i : Site h) := propagate R hv i 0
  have hw := he 0
  rw [hh (0+h)] at hw
  have hc : Clear (R 0) := by
    intro x hx hy
    apply hk 0 x hx (x+m) (by rwa [hh (0+h)])
    exact Or.inl rfl
  obtain ⟨x,hx⟩ := Rings.indep_star (ratio hm) (hc.indep hm) (by omega)
  exact ⟨x,fun i y => by rw [hh i]; exact hx y⟩

noncomputable def hits (R : Site h → Finset (Site m)) (L : Site h → Site m) :=
  univ.filter fun i => L i ∈ R i

theorem sees {L : Site h → Site m} : i ∈ hits R L ↔ L i ∈ R i := by simp [hits]

theorem Speed.rows (s : Speed h m d u) (b : Site m) (c : Site h) (r : ℕ)
    (R : Site h → Finset (Site m)) :
    ∑ z ∈ range (period h * period m), (hits R (roll u b d c (r+z))).card =
      period h * ∑ i, (R i).card := by
  simp only [hits,card_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  simpa only [← card_filter,filter_mem_eq_inter,univ_inter] using
    s.frequency b c r i (fun x => if x ∈ R i then 1 else 0)

theorem count_rows (s : Speed h m d u) {x : ℕ}
    (e : period h*x+period h*d = period h*period m*h) : x = period h*m := by
  have hv := s.length
  apply Nat.eq_of_mul_eq_mul_left (show 0 < period h by unfold period; omega)
  apply Nat.add_right_cancel (m := period h*d)
  rw [e]
  unfold period
  rw [hv]
  ring

end FracDenom.OddPal
