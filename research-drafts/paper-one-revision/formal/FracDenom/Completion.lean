/-
Completion with arbitrary vertex demands. The histogram includes
the blank word. Extra symbols are allowed only at this word.
-/
import FracDenom.BlockFixed
import FracDenom.FullUniform

open Finset SimpleGraph
namespace FracDenom.Tables
open LPBasis

variable {M V R : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : M → V} {d : V → ℕ} {z : Word M → ℕ} {q e : ℕ}

def blank (M : Type) : Word M := fun _ => false

def hidden (a : M → V) := univ \ univ.image a
def limit (a : M → V) := rayBound (hidden a).card

omit [DecidableEq M] in
theorem hidden_card (ha : Function.Injective a) :
    (hidden a).card = Fintype.card V - Fintype.card M := by
  rw [hidden,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ ha,
    card_univ,card_univ]

def load [AddCommMonoid R] (w : Finset V → R) (v : V) :=
  ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I

def Legal [Zero R] (G : SimpleGraph V) (w : Finset V → R) :=
  ∀ I : Finset V, ¬G.IsIndepSet (I : Set V) → w I = 0

def histogram (z : Word M → ℕ) (q e : ℕ) (b : Word M) :=
  q*z b + if b = blank M then e else 0

def Plan (G : SimpleGraph V) (a : M → V) (d : V → ℕ) (z : Word M → ℕ) (q e : ℕ) :=
  ∃ w : Finset V → ℕ, Legal G w ∧ (∀ v, load w v = q*d v) ∧ observe a w = histogram z q e

def SplitPlan (G : SimpleGraph V) (a : M → V) (d : V → ℕ) (z : Word M → ℕ) :=
  ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧ Legal G w ∧
    (∀ v, load w v = d v) ∧ ∀ b, observe a w b = z b

theorem marginal [CommSemiring R] (a : M → V) (w : Finset V → R) (i : M) :
    ∑ b ∈ univ.filter (fun b : Word M => b i), observe a w b = load w (a i) := by
  have he (b : Word M) : (if b i then observe a w b else 0) =
      ∑ I ∈ univ.filter (fun I => bits a I = b), (if a i ∈ I then w I else 0) := by
    rw [observe,Finset.ite_sum_zero]
    refine sum_congr rfl fun I hI => ?_
    rw [← (mem_filter.mp hI).2]; simp [bits]
  rw [sum_filter]
  simp_rw [he]
  rw [sum_fiberwise,← sum_filter]; rfl

theorem mass [CommSemiring R] (a : M → V) (w : Finset V → R) :
    ∑ b, observe a w b = ∑ I, w I := sum_fiberwise _ _ _

theorem marks {x y : Finset V → ℝ} (h : ∀ b, b ≠ blank M → observe a y b = observe a x b)
    (i : M) : load y (a i) = load x (a i) := by
  rw [← marginal a,← marginal a]
  refine sum_congr rfl fun b hb => h b ?_
  intro e
  have := (mem_filter.mp hb).2
  simp [e,blank] at this

omit [DecidableEq M] in
theorem Plan.divide (h : Plan G a d z q e) (hq : 0 < q) :
    ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧ Legal G w ∧
      (∀ v, load w v = d v) ∧ (∀ b, b ≠ blank M → observe a w b = z b) ∧
      observe a w (blank M) = z (blank M) + (e:ℝ)/q := by
  obtain ⟨w,hw,hd,hz⟩ := h
  let x (I) := (w I:ℝ)/q
  have he (b) : observe a x b = (histogram z q e b:ℝ)/q := by
    rw [← hz]; simp [observe,x,← sum_div]
  refine ⟨x,fun _ => by unfold x; positivity,fun I h => by simp [x,hw I h],?_,?_,?_⟩
  · intro v
    unfold load x
    rw [← sum_div,← Nat.cast_sum,show (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I) = q*d v from hd v,Nat.cast_mul,mul_div_cancel_left₀ _
      (by positivity)]
  · intro b hb
    rw [he]; simp [histogram,hb,mul_div_cancel_left₀ _ (show (q:ℝ) ≠ 0 by positivity)]
  · rw [he]; simp [histogram,add_div,mul_div_cancel_left₀ _ (show (q:ℝ) ≠ 0 by positivity)]

omit [DecidableEq M] in
theorem Plan.split (h : Plan G a d z q 0) (hq : 0 < q) : SplitPlan G a d z := by
  obtain ⟨w,hp,hw,hd,he,hb⟩ := h.divide hq
  refine ⟨w,hp,hw,hd,fun b => ?_⟩
  by_cases h : b = blank M
  · simpa [h] using hb
  exact he _ h

omit [DecidableEq M] in
theorem Plan.pad {w : Finset V → ℕ} (hw : Legal G w) (hd : ∀ v, load w v = q*d v)
    (he : ∀ b, b ≠ blank M → observe a w b = q*z b)
    (hb : observe a w (blank M) ≤ q*z (blank M)) : Plan G a d z q 0 := by
  let r := q*z (blank M) - observe a w (blank M)
  let y (I : Finset V) := w I + if I = ∅ then r else 0
  refine ⟨y,?_,?_,?_⟩
  · intro I hi
    have h : I ≠ ∅ := by intro e; apply hi; rw [e]; simp
    simp [y,h,hw I hi]
  · intro v
    rw [← hd]
    exact sum_congr rfl fun I hI => by
      simp [y,ne_empty_of_mem (mem_filter.mp hI).2]
  · funext b
    have h : bits a ∅ = blank M := by funext i; simp [bits,blank]
    unfold observe histogram
    simp only [y,sum_add_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,h,ite_self,add_zero]
    by_cases hh : b = blank M
    · subst b
      simpa [r,observe] using Nat.add_sub_of_le hb
    · simpa [observe,Ne.symm hh] using he b hh

end FracDenom.Tables
