/-
Setting T keeps exactly the factors whose labels contain T.
This proves both directions of the integral and real images,
including the case where there are no surviving factors.
-/
import FracDenom.FullSlots

open Finset SimpleGraph
namespace FracDenom.Tables.Layout
open Palettes Rings Diagram

variable {I J M : Type} [Fintype M] [DecidableEq M] {p k : ℕ}
    [Fintype I] {D : Family J M}
    {A : ListOf p k D I} (B : Layout A)

def net (T : Finset J) := select (Palettes.graph B.P) B.e T

theorem sub (T : Finset J) : Palettes.graph B.P ≤ B.net T := le_sup_left

theorem enabled (T : Finset J) (i : I) :
    Enabled (B.net T) (some i) ↔ T ⊆ A.label i := by
  constructor
  · intro he j hj
    have hn : (B.e j).1 ≠ (B.e j).2 := by
      intro h
      have he := B.switches.independent (a₁ := (j,false)) (a₂ := (j,true)) h
      exact Bool.false_ne_true (congrArg Prod.snd he)
    exact (B.test i j).mp (he.2 (Or.inr ⟨j,hj,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hn⟩⟩))
  · intro h
    refine ⟨B.exact i,?_⟩
    rintro v w (he|⟨j,hj,e⟩)
    · exact he _
    have hd := (B.test i j).mpr (h hj)
    rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hd
    · exact hd.symm

variable {R : Type} [CommSemiring R]

theorem project {c : Option I → R} {T : Finset J}
    (he : ∀ i, c i ≠ 0 → Enabled (B.net T) i) :
    c none = 0 ∧ ∀ i, c (some i) ≠ 0 → T ⊆ A.label i :=
  ⟨by by_contra hn; exact B.dead (he _ hn).1,fun i hi => (B.enabled _ _).mp (he _ hi)⟩

theorem push {c : I → R} {T : Finset J} (he : ∀ i, c i ≠ 0 → T ⊆ A.label i) :
    ∀ i : Option I, i.elim 0 c ≠ 0 → Enabled (B.net T) i := by
  rintro (_|i) hi
  · exact (hi rfl).elim
  · exact (B.enabled _ _).mpr (he i hi)

theorem panels {c : Option I → R} (hz : c none = 0) (b : Word M) :
    (∑ i, c i * panel B.a i b) = ∑ i, c (some i) * (A.gen i).2 b := by
  rw [Fintype.sum_option]
  simp [hz,B.value]

theorem scale {c : Option I → ℕ} (hz : c none = 0) :
    amount B.P c = k * ∑ i, c (some i)*(A.gen i).1 := by
  rw [amount,Fintype.sum_option,hz,zero_mul,zero_add,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [B.size]; ring

variable [DecidableEq I] (h : Ratio p k)
include h

theorem laws (T : Finset J) (z : Word M → ℝ) :
    AtWeight (B.net T) B.a ((p:ℝ)/k) z ↔ A.hull T z := by
  rw [read_face B.a h (B.sub T)]
  constructor
  · rintro ⟨c,hc,he,hs,hw⟩
    obtain ⟨hz,ha⟩ := B.project he
    refine ⟨fun i => c (some i),fun _ => hc _,ha,?_,fun b => (hw b).trans (B.panels hz b)⟩
    simpa [Fintype.sum_option,hz,B.size] using hs
  · rintro ⟨c,hc,he,hs,hw⟩
    let f (i : Option I) := i.elim 0 c
    have hz : f none = 0 := rfl
    refine ⟨f,?_,B.push he,?_,fun b => (hw b).trans (B.panels hz b).symm⟩
    · rintro (_|i)
      · exact le_refl _
      · exact hc i
    · simpa [Fintype.sum_option,f,B.size] using hs

theorem counts (T : Finset J) (t : ℕ) (z : Word M → ℕ) :
    Seen (B.net T) B.a (k*t) (p*t) z ↔ (t,z) ∈ D T := by
  rw [read_count B.a h (B.sub T),A.apply]
  constructor
  · rintro ⟨c,he,hs,hw⟩
    obtain ⟨hz,ha⟩ := B.project he
    rw [B.scale hz] at hs
    exact ⟨fun i => c (some i),ha,Nat.eq_of_mul_eq_mul_left h.den hs,
      fun b => (hw b).trans (B.panels hz b)⟩
  · rintro ⟨c,he,hs,hw⟩
    let f (i : Option I) := i.elim 0 c
    have hz : f none = 0 := rfl
    exact ⟨f,B.push he,(B.scale hz).trans (congrArg (k*·) hs),
      fun b => (hw b).trans (B.panels hz b).symm⟩

end FracDenom.Tables.Layout
