/-
Every finitely generated count monoid in the admissible box, including
its holes, on a plane graph. Specialize to any prescribed set of tight folds.
-/
import FracDenom.BoardPolytope
import FracDenom.RoundMonoid

open SimpleGraph Finset
namespace FracDenom
open PlanarEmbed
variable {m k : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : Fin m → V} {S : AddSubmonoid (ℕ × (Fin m → ℕ))} {q : V → Board.Point}

namespace Board

structure MonoidModel (S : AddSubmonoid (ℕ × (Fin m → ℕ))) (G : SimpleGraph V)
    (a : V) (b : Fin m → V) (q : V → Point) : Prop where
  chi : fracChromaticNumber G = 3
  degree : DegLE G 4
  plane : IsStraightLineEmbedding G q
  distinct : Function.Injective b
  disj : ∀ i, a ≠ b i
  joins : ∀ i, ¬ G.Adj a (b i) ∧ IsStraightLineEmbedding (G ⊔ edge a (b i)) q ∧
    DegLE (G ⊔ edge a (b i)) 4
  margin : Margin G a b
  face : image3 G a b = convexHull ℝ (slopes S)
  tight : ∀ p : ℕ × (Fin m → ℕ), p ∈ S ↔ Occurs G a b p.1 (3*p.1) p.2

theorem MonoidModel.minimum (h : MonoidModel S G a b q)
    {x : Fin m → ℝ} (hx : x ∈ convexHull ℝ (slopes S))
    (s : ℕ) (z : Fin m → ℕ) (hz : ∀ i, Near (s * x i) (z i)) [Decidable ((s,z) ∈ S)] :
    LeastPalette G a b s z (if (s,z) ∈ S then 3*s else 3*s+1) := by
  rw [← h.face] at hx
  obtain ⟨f,hf,he⟩ := hx
  exact h.margin.minimum f hf (fun i => by rw [he]; exact hz i) (h.tight (s,z)).symm

theorem Margin.folds {I : Type} {b : I → V} (h : Margin G a b)
    (hχ : fracChromaticNumber G = 3) (s : ℕ) {P : Prop} [Decidable P]
    (hp : (∃ z, Occurs G a b s (3*s) z) ↔ P) :
    LeastFold G s (if P then 3*s else 3*s+1) := by
  have hl (n) (hn : HasFold G s n) : 3*s ≤ n := by
    obtain ⟨z,hz⟩ := (hasFold_iff G a b s n).mp hn
    obtain ⟨v,hv⟩ := h.triangle
    obtain ⟨Ω,_,_,f,rfl,-⟩ := hz
    exact f.lower hv
  split
  · exact ⟨(hasFold_iff G a b s _).mpr (hp.mpr ‹P›),hl⟩
  · refine ⟨(hasFold_iff G a b s _).mpr ?_,fun n hn => ?_⟩
    · obtain ⟨f,hf⟩ := exists_optimal G
      exact ⟨_,h.spare f (hf.trans hχ) s (fun i => ⌊s * eventMass f.w {a} {b i}⌋₊)
        (fun i => Near.floor (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ => f.nonneg _)))⟩
    · have hne : n ≠ 3*s := fun e => ‹¬P› (hp.mp ((hasFold_iff G a b s _).mp (e ▸ hn)))
      have := hl n hn
      omega

/-- The unmarked s-fold chromatic number on the very same graph. -/
theorem MonoidModel.folds (h : MonoidModel S G a b q) (s : ℕ) [Decidable (∃ z, (s,z) ∈ S)] :
    LeastFold G s (if ∃ z, (s,z) ∈ S then 3*s else 3*s+1) :=
  h.margin.folds h.chi s (exists_congr fun z => (h.tight (s,z)).symm)

end Board

/-- The bound is for the supplied generating list, which need not be minimal. -/
theorem Base3.Generators.planar {gen : Fin k → ℕ × (Fin m → ℕ)}
    (h : Base3.Generators S gen) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x : U)
      (y : Fin m → U) (p : U → Board.Point), Board.MonoidModel S H x y p ∧
      Fintype.card U ≤ 164 * (12 + 6 * (m+k) + 5421 *
        ∑ r, (CarrySave.rowOnes (gA gen) gc r + Base3.rowLength (gA gen) gc r) + 1).choose 2 := by
  obtain ⟨hne,hbox⟩ := h.polytope
  obtain ⟨U,i1,i2,H,x,y,p,hM,hr,hN⟩ := Direct.planar_polytope (gA gen) gc hne hbox
  have hr' := hr.restrict (v := Fin.castAdd k) (Fin.castAdd_injective m k)
  refine ⟨U,i1,i2,H,x,y ∘ Fin.castAdd k,p,
    ⟨hM.exact.chi,hM.degree,hM.plane,
      hM.distinct.comp (Fin.castAdd_injective m k),
      fun i => disjoint_singleton.mp (hM.exact.disj (Fin.castAdd k i)),
      fun i => hM.joins (Fin.castAdd k i),
      hr',h.image hM.exact,fun p => ?_⟩,hN⟩
  exact (h.projection hM.exact p).trans (hr'.tight p.1 p.2).symm

theorem planar_monoid (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (hbound : ∀ p ∈ S, ∀ i, p.2 i ≤ p.1) (hnz : ∃ p ∈ S, p ≠ 0) :
    S.FG ↔ ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x : U)
      (y : Fin m → U) (p : U → Board.Point), Board.MonoidModel S H x y p := by
  constructor
  · intro hfg
    obtain ⟨k,gen,hg⟩ := Base3.generators_of_fg S hbound hnz hfg
    obtain ⟨U,i1,i2,H,x,y,p,h,-⟩ := hg.planar
    exact ⟨U,i1,i2,H,x,y,p,h⟩
  · rintro ⟨U,_,_,H,x,y,p,h⟩
    have he : S = Base3.colorMonoid H {x} (fun i => {y i}) := by
      ext p
      rw [h.tight,h.margin.tight,Base3.mem_colorMonoid]
    rw [he]; exact Base3.colorMonoid_fg _ _ _

theorem planar_folds (D : AddSubmonoid ℕ) (hn : ∃ s ∈ D, 0 < s)
    [DecidablePred (fun s => s ∈ D)] :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (p : U → Board.Point),
      IsStraightLineEmbedding H p ∧ fracChromaticNumber H = 3 ∧ DegLE H 4 ∧
      ∀ s : ℕ, LeastFold H s (if s ∈ D then 3*s else 3*s+1) := by
  classical
  let e : ℕ →+ ℕ × (Fin 0 → ℕ) :=
    ⟨⟨fun s => (s,0),rfl⟩,fun s t => Prod.ext rfl (zero_add _).symm⟩
  let T := D.map e
  have hd : T.FG := (Nat.addSubmonoid_fg D).map e
  obtain ⟨r,hr,hr'⟩ := hn
  have hne : ∃ p ∈ T, p ≠ 0 :=
    ⟨e r,⟨r,hr,rfl⟩,fun he => hr'.ne' (congrArg Prod.fst he)⟩
  obtain ⟨U,j,k,H,x,y,p,h⟩ := (planar_monoid T (fun _ _ i => Fin.elim0 i) hne).mp hd
  refine ⟨U,j,k,H,p,h.plane,h.chi,h.degree,fun s => ?_⟩
  refine h.margin.folds h.chi s ?_
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨t,ht,he⟩ := (h.tight (s,z)).mpr hz
    have : t = s := congrArg Prod.fst he
    exact this ▸ ht
  · intro hs
    exact ⟨0,(h.tight (s,0)).mp ⟨s,hs,rfl⟩⟩

end FracDenom
