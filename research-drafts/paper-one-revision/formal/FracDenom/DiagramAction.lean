/-
Restriction and extension at a setting of the logical controls.
The auxiliary coefficients and the controls are forgotten when
reading the marked vector.
-/
import FracDenom.DiagramApprox
import FracDenom.DiagramLinks
import FracDenom.DiagramCore
import FracDenom.FoldSum

open SimpleGraph
set_option synthInstance.maxSize 3000
namespace FracDenom.Diagram

variable {V J R : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m L : ℕ} {a : V} {M : Family J m} {S : AddSubmonoid (Data m)}

structure Profile (S : AddSubmonoid (Data m)) (L : ℕ) (G : SimpleGraph V)
    (a : V) (b : Fin m → V) : Prop where
  real : image3 G a b ⊆ convexHull ℝ (slopes S)
  exact : ∀ s : ℕ, ∀ z, Occurs G a b s (3*s) z ↔ (s,z) ∈ S
  spare : ∀ s d : ℕ, 0 < s → 0 < d → ∀ z, (∀ i, z i ≤ s) →
    Within S L s d z → Occurs G a b s (3*s+d) z

theorem Profile.face {b : Fin m → V} (e : Profile S L G a b) :
    image3 G a b = convexHull ℝ (slopes S) :=
  Set.Subset.antisymm e.real
    (hull_subset_image3 (fun _ hp => ((e.exact _ _).mpr hp).toInt))

variable [Fintype R] [DecidableEq J] {A : ListOf M R} {T : Finset J}
    {b : Index J R m → V} {s n : ℕ} {z : Fin m → ℕ}

omit [Fintype R] [DecidableEq J] in
theorem enable {k : Index J R m → ℕ} (f : Occurs G a b s n k) (hk : Locked T k)
    (hz : ∀ i, k (out i) = z i) :
    Occurs (active G a (b ∘ ctrl) T) a (b ∘ out) s n z := by
  obtain ⟨Ω,i,j,g,hg,he⟩ := f
  exact ⟨Ω,i,j,install g ((he _).trans hk.1) (fun l hl => (he _).trans (hk.2 l hl)),
    hg,fun l => (he _).trans (hz l)⟩

omit [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq J] in
theorem disable (ha : ∀ j, a ≠ b (ctrl j))
    (f : Occurs (active G a (b ∘ ctrl) T) a (b ∘ out) s n z) :
    ∃ k, Occurs G a b s n k ∧ Locked T k ∧ ∀ i, k (out i) = z i := by
  obtain ⟨Ω,i,j,g,hg,he⟩ := f
  have h := lock_edge (c := b ∘ ctrl) (G := G) (T := T) ha
  refine ⟨fun r => g.joint a (b r),
    ⟨Ω,i,j,g.pull id (fun _ _ h => Or.inl (Or.inl h)),hg,fun _ => rfl⟩,
    ⟨g.joint_zero.mpr (g.separate h.1),fun l hl => g.joint_zero.mpr
      (g.separate (h.2 l hl))⟩,he⟩

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem origin {a : V} {b : Fin m → V} (h : Regular M) (T : Finset J) (z : Fin m → ℕ) :
    Occurs G a b 0 (3*0) z ↔ (0,z) ∈ M T := by
  constructor
  · rintro ⟨Ω,i,j,f,_,he⟩
    have hz : z = 0 := funext fun r => Nat.eq_zero_of_le_zero
      ((he r).symm.trans_le (f.joint_le _ _))
    rw [hz]; exact (M T).zero_mem
  · intro hs
    have hz : z = 0 := funext fun r => Nat.eq_zero_of_le_zero (h.admissible T _ hs r)
    rw [hz]; exact Occurs.zero

namespace Core
variable (e : Core (A.Feasible L) G a b)
include e

theorem profile (h : Regular M) (hl : 0 < L) (T : Finset J) :
    Profile (M T) L (active G a (b ∘ ctrl) T) a (b ∘ out) := by
  have ha (j) : a ≠ b (ctrl j) := e.apart _
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨f,hf,hx⟩
    let y (i) := eventMass f.w {a} {b i}
    have hy : A.Feasible L 1 y := e.real (f.relax sub) hf
    have hh := lock_edge (c := b ∘ ctrl) (G := G) (T := T) ha
    have hk : Locked T y := ⟨mass_zero f hh.1,fun j hj => mass_zero f (hh.2 j hj)⟩
    obtain ⟨ht,he⟩ := hy.decode hk
    have he' : A.observation (y ∘ coeff) = x := funext fun i => (he i).trans (hx i)
    exact he' ▸ ht.hull h
  · intro s z
    by_cases hs : 0 < s
    · rw [A.integer L]
      constructor
      · intro f
        obtain ⟨k,hk,hk',he⟩ := disable ha f
        exact ⟨k,(e.exact _ hs _).mp hk,hk',he⟩
      · rintro ⟨k,hk,hk',he⟩
        exact enable ((e.exact _ hs _).mpr hk) hk' he
    rw [show s = 0 by omega]; exact origin h T z
  · intro s d hs hd z hz he
    obtain ⟨y,u,hy,hu,hk,ho⟩ := A.affordable hl hs hd hz he
    exact enable (e.window _ _ hs hd _ hy u hu) hk ho

theorem absent (j : Option J) : ¬ G.Adj a (b (ctrl j)) := by
  obtain ⟨n,hn,hc⟩ := A.controls L
  obtain ⟨Ω,i,k,f,hf,he⟩ := (e.exact 1 one_pos n).mpr (by simpa using hn)
  intro h
  exact one_ne_zero (((he (ctrl j)).trans (hc j)).symm.trans
    (f.joint_zero.mpr (f.separate h)))

end Core
end FracDenom.Diagram
