/-
Recovering the equal bins of a tight circular coloring. Each symbol
defines a position. Equal lengths then follow from the moving sums
and the unit k modulo p.
-/
import FracDenom.CircleSet

open Finset SimpleGraph
namespace FracDenom.Rings
variable {p k s t : ℕ} [NeZero p] {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def bins (c : Ω → ZMod p) (U : Finset (ZMod p)) := univ.filter fun o => c o ∈ U

omit [NeZero p] [DecidableEq Ω] in
@[simp] lemma mem_bins {c : Ω → ZMod p} {U : Finset (ZMod p)} {o : Ω} :
    o ∈ bins c U ↔ c o ∈ U := by simp [bins]

omit [NeZero p] [DecidableEq Ω] in
lemma bin_sum (c : Ω → ZMod p) (U : Finset (ZMod p)) :
    (bins c U).card = ∑ x ∈ U, (bins c {x}).card := by
  rw [card_eq_sum_card_fiberwise (f := c) (t := U) (fun _ h => mem_bins.mp h)]
  refine sum_congr rfl fun x hx => congrArg Finset.card ?_
  ext o
  simp only [mem_filter,mem_bins,mem_singleton]
  exact ⟨And.right,fun e => ⟨e.symm ▸ hx,e⟩⟩

lemma hits (f : Fold (circle p k) Ω s) :
    ∑ o, (f.cls o).card = p*s := by
  simp only [Fold.cls,card_filter]
  rw [sum_comm]
  have he (i) : ∑ o, (if o ∈ f.colors i then 1 else 0 : ℕ) = s := by
    rw [← card_filter]; simpa using f.size i
  simp [he,ZMod.card]

theorem lower (h : Ratio p k) (f : Fold (circle p k) Ω s) : p*s ≤ k*Fintype.card Ω := by
  rw [← hits f,mul_comm k]
  simpa using sum_le_sum (s := univ) fun o _ => indep_bound h (f.indep o)

theorem positions (h : Ratio p k) (f : Fold (circle p k) Ω (k*t))
    (hn : Fintype.card Ω = p*t) :
    ∃ c : Ω → ZMod p, ∀ i, f.colors i = bins c (arc k i) := by
  have he := sum_eq_sum_iff_of_le (s := univ) (fun o _ => indep_bound h (f.indep o))
  have hc : ∀ o, (f.cls o).card = k := by
    intro o
    exact he.mp (by rw [hits]; simp [hn]; ring) _ (mem_univ o)
  choose c he using fun o => indep_star h (f.indep o) (hc o)
  refine ⟨c,fun i => ?_⟩
  ext o
  rw [mem_bins,← he,Fold.mem_cls]

lemma all_equal (h : Ratio p k) {m : ZMod p → ℕ} (hm : ∀ a, m a = m (a+k)) (a b : ZMod p) :
    m a = m b := by
  have step (j : ℕ) : m a = m (a+j*k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact ih.trans (hm _)
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime k p).mpr h.reduced.symm
  let d := (b-a)*(↑u⁻¹ : ZMod p)
  have e := step d.val
  rw [ZMod.natCast_zmod_val,← hu] at e
  simpa [d,mul_assoc] using e

omit [DecidableEq Ω] in
theorem equal_bins (h : Ratio p k) (c : Ω → ZMod p)
    (hc : ∀ a, (bins c (arc k a)).card = k*t) (x : ZMod p) :
    (bins c {x}).card = t := by
  let m (i : ZMod p) := (bins c {i}).card
  have he (a : ZMod p) : ∑ j ∈ range k, m (a+j) = k*t := by
    have := hc a
    rwa [bin_sum,arc,sum_image (arc_inj h.lt.le _)] at this
  have hm (a : ZMod p) : m a = m (a+k) := by
    have h1 := sum_range_succ (fun j : ℕ => m (a+j)) k
    have h2 := sum_range_succ' (fun j : ℕ => m (a+j)) k
    rw [he] at h1
    rw [show (∑ j ∈ range k, m (a+↑(j+1 : ℕ))) = k*t by
      convert he (a+1) using 1
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_succ,add_comm (j:ZMod p),← add_assoc]] at h2
    simp only [Nat.cast_zero,add_zero] at h2
    omega
  have hi := he x
  rw [sum_congr (rfl : range k = range k) (fun (i : ℕ) _ => all_equal h hm (x+i) x)] at hi
  simp only [sum_const,card_range,smul_eq_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left h.den hi

structure Decodes (f : Fold (circle p k) Ω (k*t)) (c : Ω → ZMod p) : Prop where
  read : ∀ x, f.colors x = bins c (arc k x)
  size : ∀ x, (bins c {x}).card = t

theorem decode (h : Ratio p k) (f : Fold (circle p k) Ω (k*t)) (hn : Fintype.card Ω = p*t) :
    ∃ c, Decodes f c := by
  obtain ⟨c,hc⟩ := positions h f hn
  exact ⟨c,hc,equal_bins h c (fun i => (hc i) ▸ f.size i)⟩

namespace Decodes
variable {f : Fold (circle p k) Ω (k*t)} {c : Ω → ZMod p} (h : Decodes f c)
include h

omit [DecidableEq Ω] in
lemma card (U : Finset (ZMod p)) : (bins c U).card = U.card * t := by
  rw [bin_sum]
  simp [h.size]

omit [DecidableEq Ω] in
lemma copy (r : Ratio p k) {X : Finset Ω} (i : ZMod p) (hn : X.card = k*t)
    (he : ∀ j, (circle p k).Adj i j → Disjoint X (f.colors j)) : X = f.colors i := by
  apply eq_of_subset_of_card_le _ (by rw [hn,f.size])
  intro o ho
  rw [h.read,mem_bins]
  by_contra hh
  obtain ⟨b,hb,hv⟩ := port r i _ hh
  exact disjoint_left.mp (he b hb) ho (by rw [h.read,mem_bins]; exact hv)

end Decodes
end FracDenom.Rings
