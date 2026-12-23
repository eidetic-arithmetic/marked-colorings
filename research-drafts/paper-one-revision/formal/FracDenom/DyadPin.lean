/-
The fractional price and the whole optimal face. Any graph in
the open interval from five halves to three needs width at least
three. At width two the two-fold test would already succeed.
-/
import FracDenom.DyadGraph
import FracDenom.TwoPrice

open SimpleGraph
namespace FracDenom.Dyad
open PlanarEmbed PlanarTileGrid FixedTrim Theta

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v w : V} {x p k : ℕ}

structure Pin (G : SimpleGraph V) (u v : V) (p k x : ℕ) : Prop where
  ne : u ≠ v
  missing : ¬ G.Adj u v
  plane : IsPlanar (G ⊔ edge u v)
  width : TreewidthLE (G ⊔ edge u v) 3
  not_two : ¬ TreewidthLE G 2
  degree : DegLE (G ⊔ edge u v) 10
  full : TwoConnected G
  joined : TwoConnected (G ⊔ edge u v)
  fold : HasFold G k p
  forced : Forced G u v p k x
  price : fracChromaticNumber G = (p:ℝ)/k
  optimal : ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
    f.TightAt u ∧ (0 < x → f.TightAt v) ∧ eventMass f.w {u} {v} = (x:ℝ)/k

theorem width_gap (hn : 5*k < 2*p) (hp : p < 3*k)
    (hf : HasFold G k p) (hc : fracChromaticNumber G = (p:ℝ)/k) : ¬ TreewidthLE G 2 := by
  intro h
  let d := p-2*k
  have hd : p = 2*k+d ∧ d < k := by unfold d; omega
  have hw := (Two.unmarked (s := k) (δ := d) h).mp (hd.1 ▸ hf)
  have he : HasFold G 2 5 := by
    apply (Two.unmarked (s := 2) (δ := 1) h).mpr
    intro v l r hl
    have hh := hw l hl
    by_contra! hr
    have : r*d ≤ 1*d := Nat.mul_le_mul_right d (by omega)
    omega
  have h₀ := he.ratio (by decide)
  rw [hc] at h₀
  have hk : 0 < k := by omega
  have ht : (5:ℝ)*k < 2*p := by exact_mod_cast hn
  norm_num at h₀
  field_simp at h₀
  linarith

theorem Facts.pin (h : Facts G u v w p k x) (hn : 5*k < 2*p) (hp : p < 3*k) :
    Pin G u v p k x := by
  have hk : 0 < k := by omega
  have ht (f : FracColoring G) (hf : f.weight = (p:ℝ)/k) : f.TightAt u := by
    by_cases hx : 0 < x
    · exact h.one.tight h.first hk hx f hf
    exact h.two.tight h.second hk (by omega) f hf
  have hc := le_antisymm (h.fold.ratio hk) (tight_floor ht)
  refine ⟨h.first,h.missing,h.plane,h.width,width_gap hn hp h.fold hc,h.degree,h.full,h.joined,
    h.fold,h.one,hc,?_⟩
  intro f hf
  rw [hc] at hf
  exact ⟨ht f hf,fun hx => h.one.flip.tight h.first.symm hk hx f hf,h.one.event h.first hk f hf⟩

theorem Pin.both (h : Pin G u v p k x) :
    IsPlanar G ∧ TwoConnected G ∧ DegLE G 10 ∧ TreewidthLE G 3 ∧ ¬ TreewidthLE G 2 ∧
    IsPlanar (G ⊔ edge u v) ∧ TwoConnected (G ⊔ edge u v) ∧ DegLE (G ⊔ edge u v) 10 ∧
    TreewidthLE (G ⊔ edge u v) 3 ∧ ¬ TreewidthLE (G ⊔ edge u v) 2 :=
  ⟨isPlanar_mono le_sup_left h.plane,h.full,DegLE.mono le_sup_left h.degree,
    h.width.mono le_sup_left,h.not_two,h.plane,h.joined,h.degree,h.width,
    fun g => h.not_two (g.mono le_sup_left)⟩

end FracDenom.Dyad
