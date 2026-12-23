/-
A strict input price with bounded degree and one spare name through a long prefix.
-/
import FracDenom.DoublingSample
import FracDenom.HigherFolds
import FracDenom.VetoRange
import FracDenom.ParityCost

open Finset SimpleGraph
namespace FracDenom.Doubling

open Base3 Higher Levels
variable {c b k t s q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

open Direct

def StrictAt (b L : ℕ) (G : SimpleGraph V) :=
  (∀ i, 0 < i → ¬HasFold G i (b*i)) ∧ (∀ i, 0 < i → i ≤ L → HasFold G i (b*i+1))

variable [Fintype V] [DecidableEq V]

theorem veto {x y : V} (p : RangeForces G x y 1 1 L) :
    StrictAt 3 L (G ⊔ edge x y) := by
  have ht := (p.toForces.veto (by decide) (by decide)).2.1
  constructor
  · intro i u h
    have v := h.ratio u
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity)] at v
    exact ht.not_ge v
  intro i u v
  obtain ⟨Ω,j,_,f,hΩ,w⟩ := p.box i u v 0 (fun _ => Nat.zero_le _)
  exact ⟨Ω,j,hΩ,⟨f.join (w ())⟩⟩

theorem StrictAt.raise [Fintype W] [DecidableEq W] [Nonempty V] {r : V → W}
    (p : StrictAt 3 L G) (u : Raised b G H r) : StrictAt b L H := by
  constructor
  · intro i h t
    obtain ⟨l⟩ := hasFold_mul_iff.mp t
    obtain ⟨j,-⟩ := u.same.intDown i h l
    exact p.1 _ h (hasFold_mul_iff.mpr ⟨j⟩)
  intro i h l
  have s : LeastFold G i (3*i+1) :=
    ⟨p.2 i h l,fun n g => by
      by_contra! w
      exact p.1 _ h (g.pad (by omega))⟩
  exact (u.folds (P:=False) h s).1

omit [DecidableEq V] in
theorem PrefixAt.bound (hc : 3 ≤ c) (hp : 0 < L) (h : PrefixAt c L G) :
    forcingSize L ≤ 8 * (Fintype.card V : ℝ) := by
  have a := h.cost hc hp
  apply (forcingSize_mono (show L ≤ (L/2+1)+(L/2+1) by omega)).trans
  exact (forcingSize_add ..).trans (by linarith)

end FracDenom.Doubling
