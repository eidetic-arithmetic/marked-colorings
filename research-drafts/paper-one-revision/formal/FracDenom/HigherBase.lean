/-
Raising the base of a connected triangle-covered graph of maximum degree four.
The representative vertices keep all pair masses and all optimal count vectors.
An arbitrary fold lifts with exactly the prescribed number of extra symbols.
-/
import FracDenom.ConeSize
import FracDenom.Connectivity

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom

/-- For b > 0 this is the least positive integer whose square is at least b. -/
def side (b : ℕ) := Nat.sqrt (b-1) + 1
def degreeCap (b : ℕ) := b-1 + side b

lemma side_le_iff {b t : ℕ} (hb : 0 < b) : side b ≤ t ↔ b ≤ t*t := by
  change Nat.sqrt (b-1) < t ↔ _
  rw [Nat.sqrt_lt]; omega

def highCost (b n : ℕ) := degreeCap b * ((5+2*(b-3))*n + (b-3)*(b-3+1))

lemma highCost_mono (b : ℕ) : Monotone (highCost b) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

variable {V U I : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SimpleGraph V} {H : SimpleGraph U} {b : ℕ} {r : V → U}

structure Raised (b : ℕ) (G : SimpleGraph V) (H : SimpleGraph U) (r : V → U) : Prop where
  base : 3 ≤ b
  connected : H.Connected
  covered : Covered H b
  degree : DegLE H (degreeCap b)
  injective : Function.Injective r
  marks : ∀ v, (H.neighborSet (r v)).ncard = b-1
  independent : ∀ v w, ¬ H.Adj (r v) (r w)
  joined : ∀ v w, v ≠ w → DegLE (joinAB H {r v} {r w}) (degreeCap b)
  size : Fintype.card U ≤ highCost b (Fintype.card V)
  same : Transfers G 3 H b r
  lift : ∀ {I : Type} {a : V} {u : I → V} {s n : ℕ} {z : I → ℕ}, Occurs G a u s n z →
    Occurs H (r a) (r ∘ u) s (n+(b-3)*s) z

theorem raise_base (G : SimpleGraph V) (b : ℕ) (hb : 3 ≤ b)
    (hc : G.Connected) (ht : ∀ v, TriangleAt G v) (hd : DegLE G 4) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (r : V → U),
      Raised b G H r := by
  let _ : Nonempty V := hc.nonempty
  let K := Cone.graph G (b-3)
  have he : b-1+1 = b := by omega
  have he' : 3+(b-3) = b := by omega
  have hside : b-1 < side b * side b := Nat.lt_succ_sqrt _
  let L := Square.layout hside
  let q := Square.mark K L
  have hcov := covered_three G ht
  have hK : Covered K (b-1+1) := by
    have h := Cone.covered G (b-3) hcov
    rw [he'] at h
    rw [he]; exact h
  have hpair : Transfers G 3 K (b-1+1) Sum.inl := by
    have h := Cone.transfers G (b-3) hcov
    rw [he'] at h
    rw [he]; exact h
  have htr := hpair.trans (Square.transfers L hK)
  rw [he] at htr
  have hi : Function.Injective (q ∘ Sum.inl) := (Square.mark_injective K L).comp Sum.inl_injective
  refine ⟨_,_,_,Square.graph K L,q ∘ Sum.inl,hb,
    Square.connected K L (by omega) (Cone.connected G _ hc),?_,Square.degree K L,
    hi,fun _ => Square.mark_degree K L _,fun _ _ => Square.mark_independent K L _ _,
    fun _ _ h => Square.degree_join K L (Sum.inl_injective.ne h),
    Cone.card_le G (b-3) hd,htr,?_⟩
  · have h := Square.covered K L
    have hz : Covered (Square.graph K L) (b-1+1) := h
    rw [he] at hz; exact hz
  · intro I a u s n z hz
    exact Square.lift_fold L hK (Cone.lift_occurs G (b-3) hz)

namespace Raised

theorem lower (h : Raised b G H r) : ↑b ≤ fracChromaticNumber H := by
  obtain ⟨v⟩ := h.connected.nonempty
  obtain ⟨K,_,he,hK⟩ := h.covered v
  simpa only [he] using card_le_fracChromaticNumber_of_isClique hK

theorem chi (h : Raised b G H r) (hg : fracChromaticNumber G = 3) :
    fracChromaticNumber H = b := by
  obtain ⟨f,hf⟩ := exists_optimal G
  obtain ⟨g,hg',-⟩ := h.same.realUp f (by simpa only [Nat.cast_ofNat] using hf.trans hg)
  exact le_antisymm ((fracChromaticNumber_le _).trans_eq hg') h.lower

theorem real (h : Raised b G H r) (a : V) (u : I → V) (x : I → ℝ) :
    (∃ g : FracColoring H, g.weight = b ∧ ∀ i, eventMass g.w {r a} {r (u i)} = x i) ↔
    ∃ f : FracColoring G, f.weight = 3 ∧ ∀ i, eventMass f.w {a} {u i} = x i := by
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨f,hf,hs⟩ := h.same.realDown g hg
    exact ⟨f,by simpa using hf,fun i => (hs _ _).trans (he i)⟩
  · rintro ⟨f,hf,he⟩
    obtain ⟨g,hg,hs⟩ := h.same.realUp f (by simpa using hf)
    exact ⟨g,hg,fun i => (hs _ _).trans (he i)⟩

theorem int (h : Raised b G H r) (a : V) (u : I → V) {s : ℕ} (hs : 1 ≤ s) (x : I → ℕ) :
    (∃ g : IntColoring H b s, ∀ i, intEvent g.w {r a} {r (u i)} = x i) ↔
    ∃ f : IntColoring G 3 s, ∀ i, intEvent f.w {a} {u i} = x i := by
  constructor
  · rintro ⟨g,he⟩
    obtain ⟨f,hf⟩ := h.same.intDown s hs g
    exact ⟨f,fun i => (hf _ _).trans (he i)⟩
  · rintro ⟨f,he⟩
    obtain ⟨g,hg⟩ := h.same.intUp s hs f
    exact ⟨g,fun i => (hg _ _).trans (he i)⟩

end Raised

namespace Direct
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sectors.Sys W C E)

/-- Both transfer statements at every base, with the same graph and
marks at all scales. -/
theorem transfer_high (b : ℕ) (hb : 3 ≤ b) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (a : U) (u : W → U),
      H.Connected ∧ Covered H b ∧ DegLE H (degreeCap b) ∧
      Fintype.card U ≤ highCost b (27+142*Fintype.card W+99*Fintype.card C) ∧
      (H.neighborSet a).ncard = b-1 ∧
      (∀ w, a ≠ u w ∧ ¬ H.Adj a (u w) ∧ (H.neighborSet (u w)).ncard = b-1 ∧
        DegLE (joinAB H {a} {u w}) (degreeCap b)) ∧
      (∀ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ →
        fracChromaticNumber H = b) ∧
      (∀ x : W → ℝ, (∃ f : FracColoring H, f.weight = b ∧ ∀ w,
        eventMass f.w {a} {u w} = x w) ↔ ∃ (Ω : Type) (_ : Fintype Ω)
        (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ ∧
          ∀ w, ∑ o ∈ univ.filter (fun o => σ o w = true), p o = x w) ∧
      ∀ s : ℕ, 1 ≤ s → ∀ x : W → ℕ, (∃ g : IntColoring H b s, ∀ w,
        intEvent g.w {a} {u w} = x w) ↔ ∃ σ : Fin s → W → Bool, ListCounts Y x σ := by
  obtain ⟨U,j,k,H,r,h⟩ := raise_base _ b hb (graph4_connected Y) (graph4_triangles Y)
    (graph4_degrees Y).1
  refine ⟨U,j,k,H,r (a4 Y),r ∘ b4 Y,h.connected,h.covered,h.degree,
    h.size.trans (highCost_mono b (card_chain_le Y)),h.marks _,fun w => ?_,
    fun _ _ _ _ hm => h.chi (graph4_chi Y hm),fun x =>
      (h.real _ _ x).trans (transfer_real4 Y x),
    fun s hs x => (h.int _ _ hs x).trans (transfer_int4_iff Y hs x)⟩
  have hne := ((graph4_degrees Y).2.2 w).1
  exact ⟨h.injective.ne hne,h.independent _ _,h.marks _,h.joined _ _ hne⟩

lemma cap_four : degreeCap 4 = 5 := by
  have he : 1 = Nat.sqrt (4-1) := Nat.eq_sqrt.mpr (by decide)
  rw [degreeCap,side,← he]

end Direct
end FracDenom
