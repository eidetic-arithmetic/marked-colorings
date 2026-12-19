/-
An explicit finite test for complete freedom above the line on a
given graph. The two determinant dimensions sum to N+1 when the
marks are distinct. No assumptions on degree or girth enter.
-/
import FracDenom.ReleaseRows

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings LPBasis

variable {M V : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : M → V} {p k q t L : ℕ} {S : Word M → Prop}

omit [DecidableEq M] in
theorem limit_pos (a : M → V) : 0 < limit a := bound_pos _

theorem cutoff_le {m u t : ℕ} (ht : t ≤ height m) :
    (rayBound u+1)*t ≤ cutoff m u := by
  have hp : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
  have hq := bound_pos u
  have he : rayBound u + 1 ≤ (2^m+1)*rayBound u := by
    rw [add_mul,one_mul]
    have : 1 ≤ 2^m*rayBound u := Nat.mul_pos hp hq
    omega
  rw [cutoff,mul_right_comm]
  exact Nat.mul_le_mul he ht

theorem cutoff_pos (m u : ℕ) : 0 < cutoff m u :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (bound_pos _)) (bound_pos _)

theorem cutoff_height (m u : ℕ) : height m ≤ cutoff m u :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (cutoff_le le_rfl)

namespace Sample
variable {x y : Sample M}

theorem rescue (h : Ratio p k) (hy : Good p k S y) (hq : q ≤ height (Fintype.card M))
    (hg : grade y = k*q) (he : Free G a p k (cutoff (Fintype.card M) (hidden a).card)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ limit a ∧ d • y ∈ seen G a := by
  have hk := h.den
  rcases (Nat.zero_le (slack y)).eq_or_lt with hz|hz
  · obtain ⟨t,ht,hw,hv⟩ := tight h hy hz.symm
    have heq := Nat.eq_of_mul_eq_mul_left hk (ht.symm.trans hg)
    subst t
    obtain ⟨d,hd,hl,hs⟩ := line_rescue h he hv (cutoff_le hq)
    refine ⟨d,hd,hl,?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := scale (x := y) d
    change Seen G a (grade (d • y)) (width (d • y)) (col (d • y))
    rw [h₁,h₂,h₃,hg,hw,mul_left_comm d k,mul_left_comm d p]
    exact (spectrum_iff G a _).mp hs
  · have hl := hg.trans_le (Nat.mul_le_mul_left k
      (hq.trans (cutoff_height _ (hidden a).card)))
    exact ⟨1,by decide,limit_pos _,by rw [one_smul]; exact short he hy hz hl⟩

theorem subtract (h : Ratio p k) (hx : Good p k S x) (hs : 0 < slack x)
    (he : Free G a p k (cutoff (Fintype.card M) (hidden a).card))
    (hl : k*cutoff (Fintype.card M) (hidden a).card < grade x) :
    ∃ z, Good p k S z ∧ 0 < slack z ∧ grade z < grade x ∧
      (z ∈ seen G a → x ∈ seen G a) := by
  obtain ⟨q,y,hy,hq,hq',hg,hw⟩ := removable (D := limit a) h hx hl
  obtain ⟨d,hd,hb,he'⟩ := rescue h hy hq' hg he
  have hm (i) (hi : y i ≠ 0) : (d • y) i < x i :=
    (Nat.mul_le_mul_right (y i) hb).trans_lt (hw i hi)
  have hp (i) : (d • y) i ≤ x i := by
    by_cases hi : y i = 0
    · simp [hi]
    · exact (hm i hi).le
  have hn : d • y ∈ space p k S := (space p k S).nsmul_mem hy _
  refine ⟨x - d • y,sub _ _ hx hn hp,?_,?_,fun hz => ?_⟩
  · change 0 < x (some none) - (d • y) (some none)
    by_cases hi : y (some none) = 0
    · simp only [Pi.smul_apply,hi,smul_zero,tsub_zero]
      exact hs
    exact Nat.sub_pos_of_lt (hm _ hi)
  · change grade x - d*grade y < grade x
    exact Nat.sub_lt (Nat.zero_lt_of_lt hl) (Nat.mul_pos hd (hg.symm ▸ Nat.mul_pos h.den hq))
  · have ht : (x - d • y) + d • y = x := funext fun i => Nat.sub_add_cancel (hp i)
    exact ht ▸ (seen G a).add_mem hz he'

theorem extend (h : Ratio p k) (hx : Good p k S x) (hs : 0 < slack x)
    (he : Free G a p k (cutoff (Fintype.card M) (hidden a).card)) : x ∈ seen G a := by
  generalize hg : grade x = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt (grade x) (k*cutoff (Fintype.card M) (hidden a).card) with hl|hl
    · exact short he hx hs hl
    obtain ⟨z,hz,hu,hr,hk⟩ := subtract h hx hs he hl
    exact hk (ih _ (hr.trans_eq hg) hz hu rfl)

end Sample

theorem finite_release (h : Ratio p k) :
    (∀ L, Free G a p k L) ↔ Free G a p k (cutoff (Fintype.card M) (hidden a).card) := by
  refine ⟨fun e => e _,?_⟩
  intro e L Ω i j s _ _ hn X hX
  have hy := Sample.encode X hX hn.le (S := fun _ => True) (fun _ => trivial)
  have hs := Sample.extend h hy (Nat.sub_pos_of_lt hn) e
  change Seen G a s (∑ b, data X b) (data X) at hs
  rw [data_total] at hs
  exact (seen_named X).mp hs

theorem all_directions (h : Ratio p k)
    (e : Free G a p k (cutoff (Fintype.card M) (hidden a).card)) (z : Record M)
    (hz : Valid p k z) :
    ∃ d : ℕ, 0 < d ∧ d ≤ limit a ∧ d • z ∈ spectrum p k G a :=
  line_rescue h ((finite_release h).mpr e _) hz le_rfl

theorem finite_penalty (h : Ratio p k) (e : Free G a p k L) (w : ¬∀ L, Free G a p k L) :
    L < cutoff (Fintype.card M) (hidden a).card := by
  by_contra! hl
  apply w
  apply (finite_release h).mpr
  exact fun hs ht hn X hx => e hs (ht.trans (Nat.mul_le_mul_left k hl)) hn X hx

end FracDenom.Tables
