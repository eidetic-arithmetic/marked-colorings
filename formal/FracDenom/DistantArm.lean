/-
One arm comprises an interval graph forced to unit overlap and a
family of separated incidence ports. The root can be specified
independently of the incidences as soon as the palette grows.
-/
import FracDenom.DistantUnit
import FracDenom.DistantWedge

open SimpleGraph Finset
namespace FracDenom.Distant
open Girth Series Rings

variable {V U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {p k g d c L : ℕ} (B : Cell V U p k g d) {H : SimpleGraph W} {x y : W}

def FreeRoot (A : Cell V U p k g d) (L : ℕ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, 0 < s → s ≤ k*L →
    extra p k s ≤ Fintype.card Ω → ∀ X Y : Finset Ω, X.card = s → Y.card = s →
    ∃ f : Fold A.Q Ω s, f.colors (A.port none) = X ∧
      ∀ i, f.colors (A.port (some i)) = Y

include B in
theorem arm (h : Ratio p k) (hl : 0 < L) (e : Band p k 1 1 L H x y)
    (hc : H.Connected) (hw : g ≤ H.egirth) (hd : DegLE H c) :
    ∃ A : Cell V (Vertex U x) p k g (d+c), FreeRoot A L := by
  let a := B.port none
  let G := Series.graph B.Q H a x
  let l := left U x
  let r := right a x
  let f (i : Option V) := i.elim (r y) (fun v => l (B.port (some v)))
  have hf (i) : first a x (f i) = B.port i := by
    cases i with
    | none => exact forget a x y
    | some => rfl
  let z : Option V ↪ Vertex U x := ⟨f,fun i j he => B.port.injective
    ((hf i).symm.trans ((congrArg (first a x) he).trans (hf j)))⟩
  have ha : ∀ i j, i ≠ j → Far G g (z i) (z j) := by
    intro i j hij
    apply left_far
    change Far B.Q g (first a x (f i)) (first a x (f j))
    rw [hf,hf]
    exact B.far _ _ hij
  have he : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {t : ℕ}, ∀ u : Fold G Ω (k*t),
      Fintype.card Ω = p*t → ∀ i j, u.colors (z i) = u.colors (z j) := by
    intro Ω m n t u hn
    have h₁ (i) : u.colors (z i) = u.colors (l a) := by
      cases i with
      | none =>
        have h₂ : u.colors (r x) = u.colors (r y) :=
          unit_equal e (u.pull r (fun _ _ q => Or.inr (map_adj_apply.mpr q))) hn
        exact h₂.symm.trans (congrArg u.colors (meet a x))
      | some v =>
        exact B.agree (u.pull l (fun _ _ q => Or.inl (map_adj_apply.mpr q))) hn (some v) none
    exact fun i j => (h₁ i).trans (h₁ j).symm
  have hp : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s ≤ k*Fintype.card Ω →
      ∀ X : Finset Ω, X.card = s → ∃ u : Fold G Ω s, ∀ i, u.colors (z i) = X := by
    intro Ω m n s hn X hX
    obtain ⟨q,hq⟩ := B.fill hn X hX
    obtain ⟨v,h₁,h₂⟩ := unit_fill h e hl hn X hX
    obtain ⟨u,hu,hu'⟩ := Series.combine q v ((hq none).trans h₁.symm)
    refine ⟨u,?_⟩
    rintro (_|i)
    · exact (hu' y).trans h₂
    · exact (hu _).trans (hq _)
  let A : Cell V (Vertex U x) p k g (d+c) :=
    ⟨G,z,wedge _ _ B.wide hw,sum_degree B.degree hd,Series.connected _ _ _ _ B.connected hc,
      ha,sum_lower B.lower,sum_tight B.tight e.tight,he,hp⟩
  refine ⟨A,?_⟩
  intro Ω m n s hs hs' hn X Y hX hY
  have hn' := (extra_strict h s).le.trans (Nat.mul_le_mul_left k hn)
  obtain ⟨q,hq⟩ := B.fill hn' Y hY
  obtain ⟨v,h₁,h₂⟩ := unit_free e hs hs' hn Y X hY hX
  obtain ⟨u,hu,hu'⟩ := Series.combine q v ((hq none).trans h₁.symm)
  exact ⟨u,(hu' y).trans h₂,fun i => (hu _).trans (hq _)⟩

end FracDenom.Distant
