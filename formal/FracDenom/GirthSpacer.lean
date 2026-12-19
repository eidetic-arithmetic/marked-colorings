/-
A connected spacer with unit coverage in every optimum at a
prescribed slope. Its order is a multiple of the fiber size.
-/
import FracDenom.GirthPrice
import FracDenom.GirthConnected
import FracDenom.CircleSlack
import FracDenom.CircleCoverage

open SimpleGraph Finset
namespace FracDenom.Girth
open Rings ColoringTransport

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {p k g d : ℕ}

structure Spacer (p k g d : ℕ) (G : SimpleGraph V) (a b : V) : Prop where
  connected : G.Connected
  degree : DegLE G d
  wide : g ≤ G.egirth
  apart : a ≠ b
  tight : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → ∀ x, f.TightAt x
  price : ∀ s, HasFold G s (roundUp p k s)

def width (p : ℕ) := 30*p + 1
def layers (p g : ℕ) := copies (width p) (30*p) g 1
def allowance (p : ℕ) := (30*p)*limit (width p)

theorem width_pos (p : ℕ) : 0 < width p := Nat.succ_pos _
theorem width_two (h : Ratio p k) : 2 ≤ width p := by
  have := h.three
  unfold width
  omega

theorem layers_pos (p g : ℕ) : 0 < layers p g := copies_pos (width_pos p) one_pos _ _

theorem spacer (h : Ratio p k) (g : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (a b : W),
      Fintype.card W = p*layers p g ∧ Spacer p k g (allowance p) H a b := by
  have hp := h.three
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hd : DegLE (circle p k) (30*p) := by
    intro x
    rw [← card_nbr]
    exact (card_le_univ _).trans ((ZMod.card p).trans_le (by omega))
  obtain ⟨H,hl,hD,hw,_⟩ := host (width_two h) hd g (h := 1) one_pos
  obtain ⟨C⟩ := color hd (show 30*p < width p from Nat.lt_succ_self _)
  have hn := layers_pos p g
  let i : Fin (layers p g) := ⟨0,hn⟩
  have hc : H.Connected := hl.connected (width_pos p) hn (Rings.connected h)
  have hb : (0 : ZMod p) ≠ 1 := zero_ne_one
  refine ⟨_,inferInstance,inferInstance,H,(0,i),(1,i),?_,hc,hD,hw,?_,?_,?_⟩
  · simp [Point,layers,ZMod.card]
  · exact fun e => hb (congrArg Prod.fst e)
  · intro f hf x
    have ht (u : FracColoring (circle p k)) (hu : u.weight = (p:ℝ)/k) :=
      tight_image h (⟨id,fun he => he⟩ : circle p k →g circle p k) u hu x.1
    exact (hl.mark (width_pos p) hn C ht f hf).1 x.2
  · exact fun s => pull_fold Prod.fst (fun _ _ e => hl.projects e) (circle_fold h s)

theorem tight_map {t : ℝ} (ht : ∀ f : FracColoring G, f.weight = t → ∀ x, f.TightAt x)
    (r : G →g H) (u : FracColoring H) (hu : u.weight = t) (x : V) : u.TightAt (r x) := by
  have hg := ht (pullFrac r (fun e => r.map_adj e) u)
    ((pullFrac_weight _ _ _).trans hu) x
  change cov (pushW (preSet r) u.w) x = 1 at hg
  rw [cov_pushW] at hg
  change cov u.w (r x) = 1
  rw [cov_eq_mul]
  simpa only [mem_preSet] using hg

end FracDenom.Girth
