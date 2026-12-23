/-
The two copies need agree only on the count of the input event.
The visible bit can have any prescribed support of the correct size.
-/
import FracDenom.DialsProduct
import FracDenom.GuardTable

open Finset
namespace FracDenom.Dials
open Branch Radix

variable {A : Type} {n s t u v z : ℕ}

abbrev Letters (A : Type) := Option (Pair A ⊕ Pair A)

def upper (i : Pair A) : Letters A := some (.inl i)
def lower (i : Pair A) : Letters A := some (.inr i)

def visible : Test (Letters A) := fun a => a none = true

variable (G : Grid A n)

def ratio (u v : ℕ) : Rule (Letters A) := fun s σ =>
  multiply G u s (restrictTo upper σ) ∧ multiply G v s (restrictTo lower σ) ∧
  tally σ (pull upper source) = tally σ (pull lower source) ∧
  tally σ visible = tally σ (pull upper out) ∧ tally σ (pull lower out) = s

def ratioCost (m n : ℕ) :=
  mulCost m n + (mulCost m n + (2*budget 6 + (2*budget 6 + budget 6)))

theorem compile_ratio [Fintype A] (u v) :
    Compiles 6 (ratioCost (Fintype.card A) n) (ratio G u v) := by
  have ha := (source_small (A := A)).small (by decide : 1 ≤ 6)
  have hb := (out_small (A := A)).small (by decide : 2 ≤ 6)
  have hc : Local 6 (visible : Test (Letters A)) := (variable_bit _ _).small (by decide)
  have he : Compiles 6 (budget 6) (fun s σ => tally σ (pull lower (out (A := A))) = s) := by
    refine (hb.pull lower).every.iff fun s σ => ?_
    rw [← tally_all]
    have := tally_not σ (pull lower out)
    omega
  exact ((compile_mul G u).pull upper).both (((compile_mul G v).pull lower).both
    (((ha.pull upper).equal (ha.pull lower)).both ((hc.equal (hb.pull upper)).both he)))

variable {G}

theorem read_ratio {σ : Fin s → Letters A → Bool}
    (h : ratio G u v s σ) (hu : u ≤ v) (hv : v < (n+1)^(n+2)) :
    ∃ t, v*t = s ∧ u*t = tally σ visible := by
  obtain ⟨a,b,d,e,f⟩ := h
  exact ⟨tally σ (pull upper source),(congrArg (v*·) d).trans
    ((multiply_counts b hv).symm.trans f),(multiply_counts a (hu.trans_lt hv)).symm.trans e.symm⟩

theorem fill_ratio (G : Grid A n) (hn : 3 ≤ n) (ha : (n+1)^2 ≤ v)
    (hu : u ≤ v) (hv : v < (n+1)^(n+2)) (hs : v*t = s)
    {p : Fin s → Bool} (hp : (univ.filter fun i => p i = true).card = u*t) :
    ∃ σ, ratio G u v s σ ∧ ∀ i, σ i none = p i := by
  have ht := (Nat.mul_le_mul_right t ha).trans_eq hs
  obtain ⟨σ,hσ,hx⟩ := fill_mul G hn (hu.trans_lt hv) ((Nat.mul_le_mul_right t hu).trans_eq hs) ht
  obtain ⟨τ,hτ,hy⟩ := fill_mul G hn hv hs.le ht
  let ζ (i : Fin s) : Letters A → Bool := fun b => Option.elim b (p i) (Sum.elim (σ i) (τ i))
  refine ⟨ζ,⟨hσ,hτ,hx.trans hy.symm,?_,?_⟩,fun i => rfl⟩
  · change tally ζ visible = tally σ out
    rw [multiply_counts hσ (hu.trans_lt hv),hx]
    refine Eq.trans ?_ hp
    unfold tally visible
    congr 3
  · change tally τ out = s
    rw [multiply_counts hτ hv,hy,hs]

theorem table (G : Grid A n) (hn : 3 ≤ n) (ha : (n+1)^2 ≤ v)
    (hu : u ≤ v) (hv : v < (n+1)^(n+2)) (s z : ℕ) :
    Guard.entry (ratio G u v) none s z ↔ ∃ t, v*t = s ∧ u*t = z := by
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    obtain ⟨t,hs,ht⟩ := read_ratio hσ hu hv
    refine ⟨t,hs,ht.trans ?_⟩
    unfold tally visible
    congr 3
  · rintro ⟨t,hs,rfl⟩
    have he : u*t ≤ s := (Nat.mul_le_mul_right t hu).trans_eq hs
    let p (i : Fin s) := decide (i.val < u*t)
    have hp : (univ.filter fun i => p i = true).card = u*t := by
      simpa [p,min_eq_right he] using Guard.prefix_count s (u*t)
    obtain ⟨σ,hσ,hh⟩ := fill_ratio G hn ha hu hv hs hp
    exact ⟨σ,hσ,by simp only [hh,hp]⟩

end FracDenom.Dials
