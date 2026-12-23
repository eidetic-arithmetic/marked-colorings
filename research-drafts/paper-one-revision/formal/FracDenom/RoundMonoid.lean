/-
One graph represents a graded count monoid, its real slope polytope, and
the zero-or-one excess on every coordinate rounding of the slope polytope.
-/
import FracDenom.RoundPolytope
import FracDenom.Semifreq3
import FracDenom.SharpLower

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {m k : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : Fin m → V} {S : AddSubmonoid (ℕ × (Fin m → ℕ))}

noncomputable def slope (p : ℕ × (Fin m → ℕ)) (i : Fin m) : ℝ := (p.2 i : ℝ) / p.1

def slopes (S : AddSubmonoid (ℕ × (Fin m → ℕ))) :=
  {x | ∃ p ∈ S, 0 < p.1 ∧ slope p = x}

def image3 (G : SimpleGraph V) (a : V) (b : Fin m → V) :=
  {x : Fin m → ℝ | ∃ f : FracColoring G, f.weight = 3 ∧
    ∀ i, eventMass f.w {a} {b i} = x i}

theorem image3_convex (G : SimpleGraph V) (a : V) (b : Fin m → V) :
    Convex ℝ (image3 G a b) := by
  rintro x ⟨f,hf,fx⟩ y ⟨g,hg,gy⟩ u v hu hv h
  let F : FracColoring G :=
    { w := fun J => u * f.w J + v * g.w J
      nonneg := fun J => add_nonneg (mul_nonneg hu (f.nonneg J)) (mul_nonneg hv (g.nonneg J))
      indep := fun J hJ => by rw [f.indep J hJ,g.indep J hJ]; ring
      cover := fun i => by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left (f.cover i) hu,
          mul_le_mul_of_nonneg_left (g.cover i) hv] }
  refine ⟨F,?_,fun i => ?_⟩
  · change (∑ J, (u * f.w J + v * g.w J)) = 3
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    change u * f.weight + v * g.weight = 3
    rw [hf,hg]; linarith
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← fx i,← gy i]
    unfold eventMass F
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]

/-- Every convex combination of slopes of tight integral colorings can be
read from a single weight-three coloring, on any graph. -/
theorem hull_subset_image3
    (h : ∀ p ∈ S, ∃ l : IntColoring G 3 p.1, ∀ i, intEvent l.w {a} {b i} = p.2 i) :
    convexHull ℝ (slopes S) ⊆ image3 G a b := by
  apply convexHull_min _ (image3_convex G a b)
  rintro x ⟨p,hp,hs,rfl⟩
  obtain ⟨l,hl⟩ := h p hp
  refine ⟨IntColoring.toFrac hs l,by rw [IntColoring.toFrac_weight]; norm_num,fun i => ?_⟩
  rw [IntColoring.toFrac_event,hl]; rfl

theorem Base3.Generators.image {gen : Fin k → ℕ × (Fin m → ℕ)}
    (h : Base3.Generators S gen) {b : Fin (m+k) → V}
    (hE : Base3.Exact (gA gen) gc G {a} (fun i => {b i})) :
    image3 G a (b ∘ Fin.castAdd k) = convexHull ℝ (slopes S) := by
  apply Set.Subset.antisymm _ (hull_subset_image3 (fun p hp => (h.projection hE p).mp hp))
  rintro x ⟨f,hf,hx⟩
  let X := fun i => eventMass f.w {a} {b i}
  obtain ⟨h0,h1,h2⟩ := (mem_gen_iff gen X).mp ((hE.real X).mp ⟨f,hf,fun i => rfl⟩)
  let w := fun j => ((gen j).1 : ℝ) * X (Fin.natAdd m j)
  have hw : ∀ j ∈ univ, 0 ≤ w j := fun j _ => mul_nonneg (by positivity) (h0 j)
  have hm : ∀ j ∈ univ, slope (gen j) ∈ convexHull ℝ (slopes S) :=
    fun j _ => subset_convexHull ℝ _ ⟨gen j,h.mem j,h.positive j,rfl⟩
  have he : x = ∑ j, w j • slope (gen j) := by
    funext i
    rw [← hx i,Finset.sum_apply]
    refine (h2 i).trans (Finset.sum_congr rfl fun j _ => ?_)
    have hp : (0 : ℝ) < (gen j).1 := by exact_mod_cast h.positive j
    simp only [w,Pi.smul_apply,smul_eq_mul,slope]
    field_simp
  rw [he]
  exact (convex_convexHull ℝ (slopes S)).sum_mem hw h1 hm

/-- A graded count monoid, its real convex hull, and the palette
at the first level above the optimum. -/
structure MonoidModel (S : AddSubmonoid (ℕ × (Fin m → ℕ))) (G : SimpleGraph V)
    (a : V) (b : Fin m → V) : Prop where
  chi : fracChromaticNumber G = 3
  degree : DegLE G 4
  left : (G.neighborSet a).ncard = 2
  right : ∀ i, (G.neighborSet (b i)).ncard = 2
  joined : ∀ i, DegLE (joinAB G {a} {b i}) 4
  rounds : Rounds G a b
  face : image3 G a b = convexHull ℝ (slopes S)
  tight : ∀ p : ℕ × (Fin m → ℕ), p ∈ S ↔ Occurs G a b p.1 (3*p.1) p.2

/-- This includes holes in the cone and all independently rounded points. -/
theorem MonoidModel.minimum (h : MonoidModel S G a b)
    {x : Fin m → ℝ} (hx : x ∈ convexHull ℝ (slopes S))
    (s : ℕ) (z : Fin m → ℕ) (hz : ∀ i, Near (s * x i) (z i)) [Decidable ((s,z) ∈ S)] :
    LeastPalette G a b s z (if (s,z) ∈ S then 3*s else 3*s+1) := by
  rw [← h.face] at hx
  obtain ⟨f,hf,he⟩ := hx
  exact h.rounds.minimum f hf (fun i => by rw [he]; exact hz i) (h.tight (s,z)).symm

/-- The bound is for the supplied generating list, which need not be minimal. -/
theorem Base3.Generators.realize {gen : Fin k → ℕ × (Fin m → ℕ)}
    (h : Base3.Generators S gen) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x : U)
      (y : Fin m → U), MonoidModel S H x y ∧
      Fintype.card U ≤ 33 * (12 + 6 * (m+k) + 5421 *
        ∑ r, (CarrySave.rowOnes (gA gen) gc r + Base3.rowLength (gA gen) gc r)) := by
  obtain ⟨hne,hbox⟩ := h.polytope
  obtain ⟨U,i1,i2,H,x,y,hM,hr,hN⟩ := Direct.rounded_polytope (gA gen) gc hne hbox
  have hr' := hr.restrict (v := Fin.castAdd k) (Fin.castAdd_injective m k)
  refine ⟨U,i1,i2,H,x,y ∘ Fin.castAdd k,
    ⟨hM.exact.chi,hM.degree,hM.left,fun i => hM.right (Fin.castAdd k i),fun i => hM.joined (Fin.castAdd k i),
      hr',h.image hM.exact,fun p => ?_⟩,hN⟩
  exact (h.projection hM.exact p).trans (hr'.tight p.1 p.2).symm

theorem rounded_monoid (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (hbound : ∀ p ∈ S, ∀ i, p.2 i ≤ p.1) (hnz : ∃ p ∈ S, p ≠ 0) :
    S.FG ↔ ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x : U)
      (y : Fin m → U), MonoidModel S H x y := by
  constructor
  · intro hfg
    obtain ⟨k,gen,hg⟩ := Base3.generators_of_fg S hbound hnz hfg
    obtain ⟨U,i1,i2,H,x,y,h,-⟩ := hg.realize
    exact ⟨U,i1,i2,H,x,y,h⟩
  · rintro ⟨U,_,_,H,x,y,h⟩
    have he : S = Base3.colorMonoid H {x} (fun i => {y i}) := by
      ext p
      rw [h.tight,h.rounds.tight,Base3.mem_colorMonoid]
    rw [he]; exact Base3.colorMonoid_fg _ _ _

/-- Existence and minimum when the marks are forgotten. -/
def HasFold (G : SimpleGraph V) (s n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω), Fintype.card Ω = n ∧ Nonempty (Fold G Ω s)

def LeastFold (G : SimpleGraph V) (s n : ℕ) : Prop :=
  HasFold G s n ∧ ∀ k, HasFold G s k → n ≤ k

theorem hasFold_mul_iff {c s : ℕ} :
    HasFold G s (c*s) ↔ Nonempty (IntColoring G c s) := by
  classical
  constructor
  · rintro ⟨Ω,_,hN,⟨f⟩⟩
    exact ⟨f.toInt hN⟩
  rintro ⟨l⟩
  obtain ⟨g,hg,hP⟩ := list_of_counts l.w l.total
  let C : V → Finset (Fin (c*s)) := fun v => univ.filter fun k => v ∈ g k
  have hd : ∀ ⦃v w⦄, G.Adj v w → Disjoint (C v) (C w) := by
    intro v w e; rw [Finset.disjoint_left]
    intro k hv hw
    exact l.indep _ (hg k) (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2 e.ne e
  have hcov (v : V) : s ≤ (C v).card := by
    unfold C; rw [hP (fun J => v ∈ J)]
    exact l.cover v
  obtain ⟨f,-⟩ := Fold.trim C hcov hd
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨f⟩⟩

theorem missing_one_needs_four (hχ : fracChromaticNumber G = 3)
    (h : ¬ HasFold G 1 3) : ¬ DegLE G 3 := by
  intro hd
  exact h (hasFold_mul_iff.mpr (Sharp.scale_one (by exact_mod_cast hχ) (Or.inr hd)))

lemma hasFold_iff {I : Type} (G : SimpleGraph V) (a : V) (b : I → V) (s n : ℕ) :
    HasFold G s n ↔ ∃ z, Occurs G a b s n z := by
  classical
  constructor
  · rintro ⟨Ω,j,hN,⟨f⟩⟩
    exact ⟨fun i => f.joint a (b i),Ω,j,inferInstance,f,hN,fun i => rfl⟩
  · rintro ⟨z,Ω,j,_,f,hN,-⟩
    exact ⟨Ω,j,hN,⟨f⟩⟩

theorem Rounds.folds {I : Type} {b : I → V} (h : Rounds G a b)
    (hχ : fracChromaticNumber G = 3) (s : ℕ) {P : Prop} [Decidable P]
    (hp : (∃ z, Occurs G a b s (3*s) z) ↔ P) :
    LeastFold G s (if P then 3*s else 3*s+1) := by
  have hl (n) (hn : HasFold G s n) : 3*s ≤ n := by
    obtain ⟨z,hz⟩ := (hasFold_iff G a b s n).mp hn
    exact hz.lower h.ports.left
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
theorem MonoidModel.folds (h : MonoidModel S G a b) (s : ℕ) [Decidable (∃ z, (s,z) ∈ S)] :
    LeastFold G s (if ∃ z, (s,z) ∈ S then 3*s else 3*s+1) :=
  h.rounds.folds h.chi s (exists_congr fun z => (h.tight (s,z)).symm)

theorem Direct.Model.folds {R : Type} [Fintype R] [DecidableEq R]
    {A : R → Fin m → ℤ} {c : R → ℤ} (h : Direct.Model A c G a b)
    (hr : Rounds G a b) {s : ℕ} (hs : 1 ≤ s)
    [Decidable (∃ z : Fin m → ℕ, ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s)] :
    LeastFold G s (if ∃ z : Fin m → ℕ, ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s
      then 3*s else 3*s+1) := by
  apply hr.folds h.exact.chi s
  refine exists_congr fun z => ?_
  rw [hr.tight,← h.exact.int s hs (fun i => (z i : ℤ))]
  simp only [Nat.cast_inj]

/-- Every nonzero additive submonoid of the natural numbers is the set
of tight folds of a connected, triangle-covered graph at the minimum
universal degree. Every other fold needs exactly one more symbol. -/
theorem prescribed_folds (D : AddSubmonoid ℕ) (hn : ∃ s ∈ D, 0 < s)
    [DecidablePred (fun s => s ∈ D)] :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      H.Connected ∧ (∀ v, TriangleAt H v) ∧ fracChromaticNumber H = 3 ∧ DegLE H 4 ∧
      ∀ s : ℕ, LeastFold H s (if s ∈ D then 3*s else 3*s+1) := by
  classical
  let e : ℕ →+ ℕ × (Fin 0 → ℕ) :=
    ⟨⟨fun s => (s,0),rfl⟩,fun s t => Prod.ext rfl (zero_add _).symm⟩
  let T := D.map e
  have hd : T.FG := (Nat.addSubmonoid_fg D).map e
  obtain ⟨r,hr,hr'⟩ := hn
  have hne : ∃ p ∈ T, p ≠ 0 :=
    ⟨e r,⟨r,hr,rfl⟩,fun he => hr'.ne' (congrArg Prod.fst he)⟩
  obtain ⟨U,j,k,H,x,y,h⟩ := (rounded_monoid T (fun _ _ i => Fin.elim0 i) hne).mp hd
  refine ⟨U,j,k,H,h.rounds.connected,h.rounds.triangles,h.chi,h.degree,fun s => ?_⟩
  refine h.rounds.folds h.chi s ?_
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨t,ht,he⟩ := (h.tight (s,z)).mpr hz
    have : t = s := congrArg Prod.fst he
    exact this ▸ ht
  · intro hs
    exact ⟨0,(h.tight (s,0)).mp ⟨s,hs,rfl⟩⟩

end FracDenom
