/-
Remove the marked rows entirely. Their demands follow from the
nonblank block totals. Compressing the solution may decrease
the blank total, which can be restored with empty classes.
-/
import FracDenom.Completion

open Finset SimpleGraph
namespace FracDenom.Tables
open LPBasis

variable {M V : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : M → V} {d : V → ℕ} {z : Word M → ℕ} {q e : ℕ}
    {w : Finset V → ℝ}

structure PartialPlan (G : SimpleGraph V) (a : M → V) (d : V → ℕ)
    (z : Word M → ℕ) (w : Finset V → ℝ) : Prop where
  pos : ∀ I, 0 ≤ w I
  legal : Legal G w
  demand : ∀ v, load w v = d v
  words : ∀ b, b ≠ blank M → observe a w b = z b

def matrix (a : M → V) (v : ↥(hidden a)) (I : Finset V) : ℤ := if v.val ∈ I then 1 else 0

omit [DecidableEq M] in
theorem reduced_rows :
    Feas (matrix a) (fun v => (d v.val : ℤ)) w ↔
      (∀ I, 0 ≤ w I) ∧ ∀ v : ↥(hidden a), load w v.val = d v.val := by
  simp [Feas,matrix,load,sum_filter]

theorem PartialPlan.small (h : PartialPlan G a d z w) :
    ∃ y, PartialPlan G a d z y ∧
      observe a y (blank M) ≤ observe a w (blank M) ∧
      (LPBasis.supp y).card ≤ (Blocks.used (blank M) z).card + (hidden a).card ∧
      ∃ q, 0 < q ∧ q ≤ limit a ∧ Clears q y := by
  have hf := (reduced_rows (a := a) (d := d)).mpr ⟨h.pos,fun v => h.demand v⟩
  have he : Blocks.Fixed (bits a) (blank M) z w := h.words
  have hm (v I) : matrix a v I = 0 ∨ matrix a v I = 1 := by unfold matrix; split <;> simp
  obtain ⟨y,hy,hu,hs,hb,hn,q,hq,hr,hc⟩ := Blocks.compress he hf hm
  rw [Fintype.card_coe] at hn hr
  obtain ⟨hp,hd⟩ := reduced_rows.mp hu
  refine ⟨y,⟨hp,fun I hi => hs I (h.legal _ hi),?_,hy⟩,hb,hn,q,hq,hr,hc⟩
  intro v
  by_cases hv : v ∈ univ.image a
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (marks (x := w) (y := y) (a := a)
      (fun b hb => (hy b hb).trans (h.words b hb).symm) i).trans (h.demand _)
  exact hd ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩

omit [DecidableEq M] in
theorem PartialPlan.round (h : PartialPlan G a d z w)
    (hc : Clears q w) (he : (q:ℝ)*observe a w (blank M) < q*z (blank M)+1) :
    Plan G a d z q 0 := by
  choose n hn using hc
  have hs (F : Finset (Finset V)) : ((∑ I ∈ F, n I : ℕ):ℝ) = (q:ℝ)*∑ I ∈ F, w I := by
    simp only [Nat.cast_sum,← hn,mul_sum]
  refine Plan.pad (w := n) ?_ ?_ ?_ ?_
  · intro I hi
    have hh := hn I
    rw [h.legal _ hi,mul_zero] at hh
    exact_mod_cast hh.symm
  · intro v
    have ht : ((load n v : ℕ):ℝ) = q*(d v:ℝ) := by rw [← h.demand,load,load,hs]
    exact_mod_cast ht
  · intro b hb
    have ht : ((observe a n b : ℕ):ℝ) = q*(z b:ℝ) :=
      by rw [← h.words b hb,observe,observe,hs]
    exact_mod_cast ht
  · have ht : ((observe a n (blank M) : ℕ):ℝ) < q*(z (blank M):ℝ)+1 := by
      rw [observe,hs]; exact he
    exact Nat.le_of_lt_succ (by exact_mod_cast ht)

theorem PartialPlan.close (h : PartialPlan G a d z w)
    (hb : ∀ i : ℕ, 0 < i → i ≤ limit a →
      (i:ℝ)*observe a w (blank M) < i*z (blank M)+1) :
    ∃ q, 0 < q ∧ q ≤ limit a ∧ Plan G a d z q 0 := by
  obtain ⟨y,hy,he,_,q,hq,hl,hc⟩ := h.small
  exact ⟨q,hq,hl,hy.round hc ((mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg q)).trans_lt (hb q hq hl))⟩

theorem SplitPlan.integral (h : SplitPlan G a d z) :
    ∃ q, 0 < q ∧ q ≤ limit a ∧ Plan G a d z q 0 := by
  obtain ⟨w,hp,hw,hd,hz⟩ := h
  exact PartialPlan.close (w := w) ⟨hp,hw,hd,fun b _ => hz b⟩
    (fun i _ _ => by rw [hz]; exact lt_add_one _)

theorem Plan.rescue {r : ℕ} (h : Plan G a d z r e) (hb : e*limit a < r) :
    ∃ q, 0 < q ∧ q ≤ limit a ∧ Plan G a d z q 0 := by
  have hr : 0 < r := Nat.zero_lt_of_lt hb
  obtain ⟨w,hp,hw,hd,hz,he⟩ := h.divide hr
  apply PartialPlan.close (w := w) ⟨hp,hw,hd,hz⟩
  intro i _ hi
  have hm : i*e < r := (mul_comm i e).trans_lt ((Nat.mul_le_mul_left e hi).trans_lt hb)
  have hh : (i:ℝ)*((e:ℝ)/r) < 1 := by
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    exact_mod_cast hm
  rw [he,mul_add]
  exact add_lt_add_right hh _

theorem completion :
    SplitPlan G a d z ↔ ∃ q, 0 < q ∧ q ≤ limit a ∧ Plan G a d z q 0 :=
  ⟨SplitPlan.integral,fun ⟨_,hq,_,h⟩ => h.split hq⟩

theorem approximate :
    SplitPlan G a d z ↔ ∃ r e, e*limit a < r ∧ Plan G a d z r e := by
  constructor
  · intro h
    obtain ⟨q,hq,_,he⟩ := h.integral
    exact ⟨q,0,by simpa using hq,he⟩
  · rintro ⟨r,e,hb,h⟩
    exact completion.mpr (h.rescue hb)

end FracDenom.Tables
