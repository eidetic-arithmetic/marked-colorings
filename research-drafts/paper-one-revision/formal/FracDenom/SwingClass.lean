/-
With equal fractional prices, disagreement is characterized
by eventual periodicity and a missing progression of multiples.
The converse already holds with one edge on a connected graph.
-/
import FracDenom.SwingWitness
import FracDenom.PriceBound

open SimpleGraph
namespace FracDenom.Swing

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ} {E : Set ℕ}

def Different (E : Set ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :=
  ∀ s, s ∈ E ↔ foldPrice G s ≠ foldPrice H s

def EqualBase (E : Set ℕ) :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : DecidableEq V) (_ : DecidableEq W)
    (G : SimpleGraph V) (H : SimpleGraph W),
    fracChromaticNumber G = fracChromaticNumber H ∧ Different E G H

theorem shift (h : TightFold G q) (hq : 0 < q) :
    ∃ t, Shifts (foldPrice G) t q (foldPrice G q) := by
  cases isEmpty_or_nonempty V with
  | inl he =>
    have hu (s : ℕ) : foldPrice G s = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using (HasFold.each G s).bound)
    exact ⟨0,fun _ _ => by simp [hu]⟩
  | inr he =>
    obtain ⟨x⟩ := he
    exact ⟨_,foldPrice.at_period hq h (atomBound_pos (Fintype.card_pos_iff.mpr ⟨x⟩))
      (foldPrice.pieces x G)⟩

theorem common (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ d > 0, TightFold G d ∧ TightFold H d := by
  obtain ⟨a,ha,hg,_⟩ := small_tight_fold G
  obtain ⟨b,hb,hh,_⟩ := small_tight_fold H
  exact ⟨a*b,Nat.mul_pos ha hb,by rw [mul_comm]; exact hg.times _,hh.times _⟩

theorem Different.regular (h : Different E G H)
    (he : fracChromaticNumber G = fracChromaticNumber H) : Regular E := by
  obtain ⟨d,hd,hg,hh⟩ := common G H
  obtain ⟨t,ht⟩ := shift hg hd
  obtain ⟨u,hu⟩ := shift hh hd
  have heq : foldPrice G d = foldPrice H d := by
    exact_mod_cast (foldPrice.tight_iff.mp hg).trans ((congrArg (· * (d:ℝ)) he).trans
      (foldPrice.tight_iff.mp hh).symm)
  refine ⟨⟨d,hd,max t u,fun s hs => ?_⟩,d,hd,fun s hs => ?_⟩
  · rw [h,h,ht _ (le_trans (le_max_left ..) hs),hu _ (le_trans (le_max_right ..) hs),heq]
    simp
  · obtain ⟨k,rfl⟩ := hs
    rw [h,mul_comm,foldPrice.mult hg,foldPrice.mult hh,heq]
    simp

theorem Single.equalBase (h : Single E) : EqualBase E := by
  classical
  obtain ⟨p,V,i,G,x,y,h⟩ := h
  refine ⟨V,V,i,i,inferInstance,inferInstance,G,_,h.values.1.trans h.values.2.symm,fun s => ?_⟩
  rw [h.price,h.edit]
  split <;> simp_all

theorem classify : EqualBase E ↔ Regular E := by
  constructor
  · rintro ⟨V,W,i,j,d,e,G,H,he,h⟩
    exact h.regular he
  exact fun h => h.single.equalBase

theorem one_edge : EqualBase E ↔ Single E :=
  ⟨fun h => (classify.mp h).single,Single.equalBase⟩

theorem finite_iff (h : E.Finite) : Single E ↔ 0 ∉ E := by
  refine ⟨?_,fun hz => (finite h hz).single⟩
  rintro ⟨p,V,i,G,x,y,he⟩
  exact he.pattern.skip (dvd_zero _)

end FracDenom.Swing
