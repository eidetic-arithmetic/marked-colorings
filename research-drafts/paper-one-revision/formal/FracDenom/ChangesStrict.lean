/-
The unequal-slope case is precisely the cofinite case. One edge
can realize a completely arbitrary finite prefix followed by the
full possible increase at every subsequent fold.
-/
import FracDenom.ChangesPrefix

open SimpleGraph
namespace FracDenom.Changes
open Swing

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {E : Set ℕ}

def Final (E : Set ℕ) := 0 ∉ E ∧ ∃ L, ∀ s > L, s ∈ E

def Gap (E : Set ℕ) :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
    (G : SimpleGraph V) (H : SimpleGraph W), Different E G H

def Insertion (E : Set ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
    G.Connected ∧ x ≠ y ∧ ¬G.Adj x y ∧ Different E G (G ⊔ edge x y)

def Strict (E : Set ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
    G.Connected ∧ x ≠ y ∧ ¬G.Adj x y ∧ Different E G (G ⊔ edge x y) ∧
    fracChromaticNumber G < fracChromaticNumber (G ⊔ edge x y)

theorem separates (h : fracChromaticNumber G < fracChromaticNumber H) :
    ∃ L, ∀ s > L, foldPrice G s < foldPrice H s := by
  obtain ⟨q,hq,hg,hh⟩ := common G H
  have he : foldPrice G q < foldPrice H q := by
    have hi := mul_lt_mul_of_pos_right h (by positivity : (0:ℝ) < q)
    rw [← foldPrice.tight_iff.mp hg,← foldPrice.tight_iff.mp hh] at hi
    exact_mod_cast hi
  let M := q*Fintype.card V
  refine ⟨(M+1)*q,fun s hs => ?_⟩
  let n := s/q
  have hm : M+1 ≤ n := (Nat.le_div_iff_mul_le hq).mpr hs.le
  have ha := (foldPrice.series G).add (n*q) (s%q)
  rw [show n*q+s%q=s by rw [mul_comm]; exact Nat.div_add_mod ..,foldPrice.mult hg] at ha
  have hr := (HasFold.each G (s%q)).bound.trans (Nat.mul_le_mul_right _
    (Nat.mod_lt s hq).le)
  have hn := Nat.mul_le_mul_left n (show foldPrice G q + 1 ≤ foldPrice H q from he)
  rw [Nat.mul_succ] at hn
  have hv : 0 ≤ fracChromaticNumber H := by
    obtain ⟨f,hf⟩ := exists_optimal H
    exact hf ▸ f.weight_nonneg
  have hl : foldPrice H (n*q) ≤ foldPrice H s := by
    have ht : (n*q:ℕ) ≤ s := by rw [mul_comm]; exact Nat.mul_div_le ..
    have hl := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht : ((n*q:ℕ):ℝ) ≤ s) hv).trans
      (foldPrice.lower H s)
    rw [← foldPrice.tight_iff.mp (hh.times n)] at hl
    exact_mod_cast hl
  rw [foldPrice.mult hh] at hl
  change foldPrice G (s%q) ≤ M at hr
  omega

theorem final_of_ne (h : Different E G H) (he : fracChromaticNumber G ≠ fracChromaticNumber H) :
    Final E := by
  refine ⟨fun hz => (h 0).mp hz ((foldPrice.series G).zero.trans
    (foldPrice.series H).zero.symm),?_⟩
  rcases he.lt_or_gt with he|he
  · obtain ⟨L,hl⟩ := separates he
    exact ⟨L,fun s hs => (h s).mpr (hl s hs).ne⟩
  obtain ⟨L,hl⟩ := separates he
  exact ⟨L,fun s hs => (h s).mpr (hl s hs).ne'⟩

theorem Final.full (h : Final E) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V) (L : ℕ),
      G.Connected ∧ x ≠ y ∧ ¬G.Adj x y ∧ Different E G (G ⊔ edge x y) ∧
      fracChromaticNumber (G ⊔ edge x y) = fracChromaticNumber G + 1 ∧
      ∀ s > L, foldPrice (G ⊔ edge x y) s = foldPrice G s + s := by
  classical
  obtain ⟨hz,L,hl⟩ := h
  let a (s : ℕ) := if s ∈ E then 1 else 0
  have hb (s : ℕ) (_ : s ≤ L) : a s + (fun _ => 0) s ≤ s := by
    dsimp only [a,add_zero]
    split
    · rename_i ht
      have : s ≠ 0 := fun e => hz (e ▸ ht)
      omega
    exact Nat.zero_le _
  obtain ⟨V,i,j,G,x,y,he,hf,_⟩ := prescribe hb one_pos (by decide : 1+0 ≤ 1)
  have hr := he.pair.joined
  refine ⟨_,i,j,G,x,y,L,he.connected,he.distinct,he.law.missing,fun s => ?_,
    by simpa using hf,fun s hs => ?_⟩
  · rw [hr]
    by_cases hs : s ≤ L
    · by_cases ht : s ∈ E <;> simp [after,hs,a,ht]
    · have ht := hl s (by omega)
      simp [after,hs,ht,show s ≠ 0 by omega]
  rw [hr]
  simp [after,hs.not_ge]

theorem strict_iff : Strict E ↔ Final E := by
  constructor
  · rintro ⟨V,i,j,G,x,y,_,_,_,h,he⟩
    exact final_of_ne h he.ne
  · intro h
    obtain ⟨V,i,j,G,x,y,_,hc,hd,hm,h,he,_⟩ := h.full
    exact ⟨V,i,j,G,x,y,hc,hd,hm,h,he ▸ by linarith⟩

theorem all_sets : Gap E ↔ Regular E ∨ Final E := by
  classical
  constructor
  · rintro ⟨V,W,i,j,G,H,h⟩
    rcases eq_or_ne (fracChromaticNumber G) (fracChromaticNumber H) with he|he
    · exact Or.inl (h.regular he)
    exact Or.inr (final_of_ne h he)
  · rintro (h|h)
    · obtain ⟨V,W,i,j,_,_,G,H,_,he⟩ := h.single.equalBase
      exact ⟨_,_,i,j,_,_,he⟩
    obtain ⟨V,i,j,G,x,y,_,_,_,he,_⟩ := strict_iff.mpr h
    exact ⟨_,_,i,i,_,_,he⟩

theorem insertion_iff : Gap E ↔ Insertion E := by
  classical
  constructor
  · intro h
    rcases all_sets.mp h with h|h
    · obtain ⟨p,V,i,G,x,y,he⟩ := h.single
      refine ⟨V,i,G,x,y,he.connected,he.distinct,he.missing,fun s => ?_⟩
      rw [he.price,he.edit]
      split <;> simp_all
    obtain ⟨V,i,_,G,x,y,hc,hd,hm,he,_⟩ := strict_iff.mpr h
    exact ⟨V,i,G,x,y,hc,hd,hm,he⟩
  rintro ⟨V,i,G,x,y,_,_,_,h⟩
  exact ⟨_,_,i,i,_,_,h⟩

end FracDenom.Changes
