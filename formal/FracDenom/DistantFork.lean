/-
The two groups of incidences receive independent sets whenever the
palette is strictly above the fractional line, up to the horizon.
-/
import FracDenom.DistantArm

open SimpleGraph Finset
namespace FracDenom.Distant
open Girth Series Rings

variable {V U : Type} [Fintype U] [DecidableEq U] {p k g d L : ℕ}

def FreeFork (A : Cell (Bool × V) U p k g d) (L : ℕ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, 0 < s → s ≤ k*L →
    extra p k s ≤ Fintype.card Ω → ∀ (X : Finset Ω) (Y : Bool → Finset Ω),
    X.card = s → (∀ t, (Y t).card = s) →
    ∃ f : Fold A.Q Ω s, f.colors (A.port none) = X ∧
      ∀ t i, f.colors (A.port (some (t,i))) = Y t

def branch (t : Bool) : Option (Bool × V) → Option V
  | none => none
  | some (u,v) => if t = u then some v else none

theorem split_branch {i j : Option (Bool × V)} (h : i ≠ j) :
    branch false i ≠ branch false j ∨ branch true i ≠ branch true j := by
  rcases i with _|⟨_|_,i⟩ <;> rcases j with _|⟨_|_,j⟩ <;> simp_all [branch]

theorem fork {A : Cell V U p k g d} (h : FreeRoot A L) :
    ∃ B : Cell (Bool × V) (Vertex U (A.port none)) p k g (d+d), FreeFork B L := by
  let a := A.port none
  let G := Series.graph A.Q A.Q a a
  let l := left U a
  let r := right a a
  let f (i : Option (Bool × V)) := i.elim (l a) (fun v =>
    if v.1 then r (A.port (some v.2)) else l (A.port (some v.2)))
  have hf (i) : first a a (f i) = A.port (branch false i) := by
    rcases i with _|⟨_|_,i⟩
    · rfl
    · rfl
    · exact forget a a _
  have ht (i) : second a (f i) = A.port (branch true i) := by
    rcases i with _|⟨_|_,i⟩
    · rfl
    · rfl
    · exact retain a a _
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    rcases split_branch hn with h₁|h₁
    · exact h₁ (A.port.injective (by rw [← hf,← hf,he]))
    · exact h₁ (A.port.injective (by rw [← ht,← ht,he]))
  let z : Option (Bool × V) ↪ Vertex U a := ⟨f,hi⟩
  have ha : ∀ i j, i ≠ j → Far G g (z i) (z j) := by
    intro i j hij
    change Far (Series.graph ..) g (f i) (f j)
    rcases split_branch hij with h₁|h₁
    · apply left_far
      rw [hf,hf]
      exact A.far _ _ h₁
    · apply right_far
      rw [ht,ht]
      exact A.far _ _ h₁
  have he : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {t : ℕ}, ∀ u : Fold G Ω (k*t),
      Fintype.card Ω = p*t → ∀ i j, u.colors (z i) = u.colors (z j) := by
    intro Ω m n t u hn
    have h₁ (i) : u.colors (z i) = u.colors (l a) := by
      rcases i with _|⟨_|_,v⟩
      · rfl
      · exact A.agree (u.pull l (fun _ _ q => Or.inl (map_adj_apply.mpr q))) hn (some v) none
      · exact (A.agree (u.pull r (fun _ _ q => Or.inr (map_adj_apply.mpr q))) hn
          (some v) none).trans (congrArg u.colors (meet a a))
    exact fun i j => (h₁ i).trans (h₁ j).symm
  have hp : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s ≤ k*Fintype.card Ω →
      ∀ X : Finset Ω, X.card = s → ∃ u : Fold G Ω s, ∀ i, u.colors (z i) = X := by
    intro Ω m n s hn X hX
    obtain ⟨q,hq⟩ := A.fill hn X hX
    obtain ⟨u,hu,hu'⟩ := Series.combine (a := a) (b := a) q q rfl
    refine ⟨u,?_⟩
    rintro (_|⟨_|_,i⟩)
    · exact (hu _).trans (hq _)
    · exact (hu _).trans (hq _)
    · exact (hu' _).trans (hq _)
  let B : Cell (Bool × V) (Vertex U a) p k g (d+d) :=
    ⟨G,z,wedge _ _ A.wide A.wide,sum_degree A.degree A.degree,
      Series.connected _ _ _ _ A.connected A.connected,
      ha,sum_lower A.lower,sum_tight A.tight A.tight,he,hp⟩
  refine ⟨B,?_⟩
  intro Ω m n s hs hs' hn X Y hX hY
  obtain ⟨q,hq,hq'⟩ := h hs hs' hn X _ hX (hY false)
  obtain ⟨v,hv,hv'⟩ := h hs hs' hn X _ hX (hY true)
  obtain ⟨u,hu,hu'⟩ := Series.combine q v (hq.trans hv.symm)
  refine ⟨u,(hu _).trans hq,?_⟩
  rintro (_|_) i
  · exact (hu _).trans (hq' i)
  · exact (hu' _).trans (hv' i)

end FracDenom.Distant
