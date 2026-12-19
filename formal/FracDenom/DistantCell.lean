/-
A supply of distant terminals forced to agree in a tight coloring
at any prescribed rational slope above two.
-/
import FracDenom.Distant
import FracDenom.GirthSpacer

open Finset SimpleGraph
namespace FracDenom.Distant
open Rings Girth

variable {V U Ω : Type} {p k g : ℕ}

def bound (p : ℕ) := p*limit (p+1)
def order (p g m : ℕ) := p*copies (p+1) p g (m+1)

structure Cell (V U : Type) [Fintype U] [DecidableEq U] (p k g d : ℕ) where
  Q : SimpleGraph U
  port : Option V ↪ U
  wide : g ≤ Q.egirth
  degree : DegLE Q d
  connected : Q.Connected
  far : ∀ i j, i ≠ j → Far Q g (port i) (port j)
  lower : (p:ℝ)/k ≤ fracChromaticNumber Q
  tight : ∀ f : FracColoring Q, f.weight = (p:ℝ)/k → ∀ x, f.TightAt x
  agree : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {t : ℕ}, ∀ f : Fold Q Ω (k*t),
    Fintype.card Ω = p*t → ∀ i j, f.colors (port i) = f.colors (port j)
  fill : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s ≤ k*Fintype.card Ω →
    ∀ A : Finset Ω, A.card = s → ∃ f : Fold Q Ω s, ∀ i, f.colors (port i) = A

structure Mount (V W U : Type) [Fintype U] [DecidableEq U] (p k g d : ℕ)
    extends Cell W U p k g d where
  slot : V → V ↪ W

def Cell.identity {d : ℕ} [Fintype U] [DecidableEq U] (B : Cell V U p k g d) :
    Mount V V U p k g d := ⟨B,fun _ => Function.Embedding.refl _⟩

theorem circle_lower [NeZero p] (h : Ratio p k) :
    (p:ℝ)/k ≤ fracChromaticNumber (circle p k) := by
  obtain ⟨m,hm,⟨n,hf,he⟩,_⟩ := small_tight_fold (circle p k)
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := hf
  classical
  have hi : (p:ℝ)*m ≤ k*(n:ℝ) := by exact_mod_cast (Rings.lower h f).trans_eq (by rw [hn])
  rw [he,← mul_assoc] at hi
  rw [div_le_iff₀ (by exact_mod_cast h.den), mul_comm]
  exact le_of_mul_le_mul_right hi (by positivity)

theorem cell (h : Ratio p k) (g : ℕ) (V : Type) [Fintype V] :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U),
      Fintype.card U = order p g (Fintype.card V) ∧ Nonempty (Cell V U p k g (bound p)) := by
  have hp := h.three
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hd : DegLE (circle p k) p := by
    intro v
    rw [← card_nbr]
    exact (card_le_univ _).trans_eq (ZMod.card p)
  let m := Fintype.card V + 1
  let n := copies (p+1) p g m
  have hn : 0 < n := copies_pos (Nat.succ_pos _) (Nat.succ_pos _) _ _
  obtain ⟨Q,hl,hD,hw,_⟩ := host (by omega : 2 ≤ p+1) hd g (h := m) (Nat.succ_pos _)
  obtain ⟨S,hs,hf⟩ := ports hD (copies_room (Nat.succ_pos p) p g m) (0 : ZMod p)
  let e : Option V ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_option,Fintype.card_coe,hs])
  let α : Option V ↪ Point (ZMod p) n :=
    ⟨fun v => (0,(e v).val),fun _ _ he => e.injective (Subtype.ext (congrArg Prod.snd he))⟩
  obtain ⟨C⟩ := color hd (Nat.lt_succ_self _)
  have ht (f : FracColoring (circle p k)) (he : f.weight = (p:ℝ)/k) (x : ZMod p) :
      f.TightAt x := tight_image h (⟨id,fun h => h⟩ : circle p k →g circle p k) f he x
  refine ⟨_,inferInstance,inferInstance,?_,⟨⟨Q,α,hw,hD,
    hl.connected (Nat.succ_pos _) hn (Rings.connected h),?_,?_,?_,?_,?_⟩⟩⟩
  · simp [Point,ZMod.card,order,m]
  · intro i j hij w
    exact (Nat.le_succ _).trans
      (hf _ (e i).property _ (e j).property (fun he => hij (e.injective (Subtype.ext he))) w)
  · rw [hl.chi (Nat.succ_pos _) hn C]
    exact circle_lower h
  · intro f he x
    exact (hl.mark (Nat.succ_pos _) hn C (fun a ha => ht a ha x.1) f he).1 x.2
  · intro Ω i j t f he a b
    by_cases ht' : 0 < t
    · obtain ⟨u,hu⟩ := hl.named (Nat.succ_pos _) hn C ht f (Nat.mul_pos h.den ht')
        (by have := h.den; rw [he]; push_cast; field_simp)
      exact (hu _).trans (hu (α b)).symm
    · have hem (x) : f.colors x = ∅ :=
        card_eq_zero.mp ((f.size x).trans (by rw [Nat.eq_zero_of_not_pos ht',mul_zero]))
      rw [hem,hem]
  · intro Ω i j s hn A ha
    obtain ⟨f,hf⟩ := ((circle_fold h s).pad ((rounded h.den).mpr hn)).prescribe
      rfl (0 : ZMod p) ha
    exact ⟨f.pull Prod.fst (fun _ _ e => hl.projects e),fun _ => hf⟩

end FracDenom.Distant
