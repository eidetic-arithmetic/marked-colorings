/-
The cost lower bound allows an arbitrary event on the color
classes. The marked edge may have any effect on the width.
-/
import FracDenom.TwoRigid

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q s : ℕ}

def ConstantEvent (G : SimpleGraph V) (E : Finset (Finset V)) (p q : ℕ) :=
  ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
    ∑ I ∈ E, f.w I = (p:ℝ)/q

theorem Forces.constant {i j : V} (h : Forces G i j q p) :
    ConstantEvent G (univ.filter (MeetsBoth {i} {j})) p q := h

theorem ConstantEvent.dvd {E : Finset (Finset V)} (h : ConstantEvent G E p q)
    (hq : 0 < q) (hr : p.Coprime q) (hs : 0 < s) (ht : TightFold G s) : q ∣ s := by
  classical
  obtain ⟨n,⟨Ω,t,rfl,⟨c⟩⟩,he⟩ := ht
  have hw : (c.fractional hs).weight = fracChromaticNumber G := by
    rw [c.fractional_weight]
    exact (div_eq_iff (by positivity)).mpr he
  have hm := h _ hw
  simp only [Fold.fractional,← sum_div,← Nat.cast_sum] at hm
  have hh := (div_eq_div_iff (by positivity) (by positivity)).mp hm
  have hn : (∑ I ∈ E, c.mult I) * q = p*s := by exact_mod_cast hh
  exact hr.symm.dvd_of_dvd_mul_left (by rw [← hn]; exact dvd_mul_left ..)

theorem even_tight (h : ∀ m, ¬ Loop G m) (hG : TreewidthLE G 2) : TightFold G 1 := by
  by_cases he : ∃ x y, G.Adj x y
  · obtain ⟨x,y,hxy⟩ := he
    exact ⟨_,(even_price h hG hxy 1).1,by simp [even_value h hG hxy]⟩
  have hem : ∀ x y, ¬G.Adj x y := fun x y e => he ⟨x,y,e⟩
  obtain ⟨s,hs,⟨n,⟨Ω,t,rfl,⟨c⟩⟩,he⟩,_⟩ := small_tight_fold G
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  rcases isEmpty_or_nonempty V with hV | hv
  · have hc : HasFold G 1 0 :=
      ⟨Fin 0,inferInstance,Fintype.card_fin _,⟨⟨fun _ => ∅,fun x => isEmptyElim x,
        fun x => isEmptyElim x⟩⟩⟩
    have h₁ := hc.ratio (by decide)
    have h₂ := Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)
    refine ⟨_,hc,?_⟩
    norm_num at h₁ ⊢
    exact le_antisymm (nonneg_of_mul_nonneg_left (he ▸ h₂) hp) h₁
  · obtain ⟨x⟩ := hv
    have hc : HasFold G 1 1 :=
      ⟨Unit,inferInstance,by simp,⟨⟨fun _ => {()},fun _ => rfl,
        fun i j a => (hem i j a).elim⟩⟩⟩
    have h₁ := hc.ratio (by decide)
    have h₂ : (s:ℝ) ≤ Fintype.card Ω := by
      exact_mod_cast ((c.size x).symm.le.trans (card_le_univ _))
    rw [he] at h₂
    refine ⟨_,hc,?_⟩
    norm_num at h₁ ⊢
    exact le_antisymm (le_of_mul_le_mul_right (by simpa using h₂) hp) h₁

theorem ConstantEvent.witness {E : Finset (Finset V)} (h : ConstantEvent G E p q)
    (hq : 1 < q) (hr : p.Coprime q) (hG : TreewidthLE G 2) :
    ∃ r, First G r ∧ q ∣ r ∧ 2*r+1 ≤ Fintype.card V := by
  rcases alternatives G with he|⟨r,hf⟩
  · have := Nat.le_of_dvd (by decide : 0 < 1)
      (h.dvd (by omega) hr (by decide) (even_tight he hG))
    omega
  · exact ⟨r,hf,h.dvd (by omega) hr hf.pos (hf.firstFold hG).2.1,hf.size⟩

theorem ConstantEvent.lower {E : Finset (Finset V)} (h : ConstantEvent G E p q)
    (hq : 1 < q) (hr : p.Coprime q) (hG : TreewidthLE G 2) :
    2*q+1 ≤ Fintype.card V := by
  obtain ⟨r,hf,hd,hs⟩ := h.witness hq hr hG
  have := Nat.le_of_dvd hf.pos hd
  omega

end FracDenom.Two
