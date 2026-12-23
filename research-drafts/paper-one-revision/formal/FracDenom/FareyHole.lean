/-
Complete a coloring with one missing incidence to intervals.
The resulting lists agree with the old ones off one site.
-/
import FracDenom.FareyArc

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings

variable {p k t : ℕ} [NeZero p] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (h : Ratio p k) (f : Fold (circle p k) Ω t)
    (hn : Fintype.card Ω*k = p*t+1)

include h hn in
theorem short (o : Ω) : k ≤ (f.cls o).card+1 := by
  let e (x : Ω) := k-(f.cls x).card
  have hs : ∑ x, e x + ∑ x, (f.cls x).card = Fintype.card Ω*k := by
    rw [← sum_add_distrib]
    simp only [e,Nat.sub_add_cancel (indep_bound h (f.indep _)),sum_const,card_univ,smul_eq_mul]
  rw [hits,hn] at hs
  have hl : e o ≤ ∑ x, e x := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ o)
  unfold e at hl
  unfold e at hs
  omega

omit [DecidableEq Ω] in
theorem total (hl : k ≤ p) (c : Ω → ZMod p) :
    ∑ a, (bins c (arc k a)).card = Fintype.card Ω*k := by
  have hx (a : ZMod p) : (bins c (arc k a)).card =
      ∑ i ∈ range k, (bins c {a+i}).card := by
    rw [bin_sum,arc,sum_image (arc_inj hl a)]
  simp_rw [hx]
  rw [sum_comm]
  have he (i : ℕ) : ∑ a : ZMod p, (bins c {a+i}).card = Fintype.card Ω := by
    refine (Equiv.sum_comp (Equiv.addRight (i:ZMod p)) (fun a => (bins c {a}).card)).trans ?_
    rw [← bin_sum]
    simp [bins]
  simp [he,mul_comm]

structure Filled (f : Fold (circle p k) Ω t) (c : Ω → ZMod p) (j : ZMod p) : Prop where
  inside : ∀ i, f.colors i ⊆ bins c (arc k i)
  equal : ∀ i, i ≠ j → f.colors i = bins c (arc k i)

include h hn in
theorem fill (hp : 2*k+2 ≤ p) : ∃ c j, Filled f c j := by
  choose c hc using fun o => anchor h hp (f.indep o) (short h f hn o)
  have hu (i) : f.colors i ⊆ bins c (arc k i) :=
    fun o ho => mem_bins.mpr (hc o i (by rw [Fold.mem_cls]; exact ho))
  have hl (i) : t ≤ (bins c (arc k i)).card := (f.size i).symm.trans_le (card_le_card (hu i))
  let e (i) := (bins c (arc k i)).card - t
  have hs : (∑ i, e i) + ∑ _ : ZMod p, t = Fintype.card Ω*k := by
    rw [← sum_add_distrib]
    simp only [e,Nat.sub_add_cancel (hl _),total h.lt.le]
  simp only [sum_const,card_univ,ZMod.card,smul_eq_mul,hn] at hs
  obtain ⟨j,hj,he⟩ := exists_ne_zero_of_sum_ne_zero (f := e) (s := univ) (by omega)
  refine ⟨c,j,hu,fun i hi => eq_of_subset_of_card_le (hu i) ?_⟩
  rw [f.size]
  rw [← sum_erase_add _ _ hj] at hs
  have hb : e i ≤ ∑ a ∈ univ.erase j, e a :=
    single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have : e i = 0 := by omega
  exact Nat.sub_eq_zero_iff_le.mp this

end FracDenom.Farey
