/-
Exact excess zero or one at every integer base. Nothing about the
choice of missing folds or projected holes changes with the base.
-/
import FracDenom.HigherBase
import FracDenom.RoundMonoid
import FracDenom.SharpPalette

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V U I Ω : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SimpleGraph V} {H : SimpleGraph U} {r : V → U} {s n b m : ℕ}
    {a : V} {u : I → V} {z : I → ℕ}

lemma Covered.fold_lower [Fintype Ω] (h : Covered G b) (v : V) (f : Fold G Ω s) :
    b*s ≤ Fintype.card Ω := by
  classical
  obtain ⟨K,-,hk,hK⟩ := h v
  have hd : (K : Set V).PairwiseDisjoint f.colors :=
    fun _ hx _ hy e => f.separate (hK hx hy e)
  have he := Finset.card_le_univ (K.biUnion f.colors)
  rw [Finset.card_biUnion hd] at he
  simpa [f.size,hk] using he

theorem Covered.tight (h : Covered G b) (hs : 1 ≤ s) :
    Occurs G a u s (b*s) z ↔ ∃ l : IntColoring G b s,
      ∀ i, intEvent l.w {a} {u i} = z i := by
  constructor
  · rintro ⟨Ω,_,_,f,hn,hf⟩
    exact ⟨f.toInt hn,fun i => (f.toInt_event hn _ _).trans (hf i)⟩
  rintro ⟨l,hl⟩
  obtain ⟨g,hg,hP⟩ := list_of_counts l.w l.total
  let C : V → Finset (Fin (b*s)) := fun v => univ.filter fun k => v ∈ g k
  have hd : ∀ ⦃v w⦄, G.Adj v w → Disjoint (C v) (C w) := by
    intro v w e; rw [Finset.disjoint_left]
    intro k hv hw
    exact l.indep _ (hg k) (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2 e.ne e
  have hsize (v) : (C v).card = s := by
    obtain ⟨K,hv,hc,ht⟩ := h v
    have he := cov_one_of_tight_clique (IntColoring.toFrac hs l) ht
      (by rw [hc,IntColoring.toFrac_weight]) hv
    have hpos : (0 : ℝ) < s := by exact_mod_cast hs
    unfold cov IntColoring.toFrac at he
    rw [← Finset.sum_div,div_eq_iff hpos.ne',one_mul] at he
    unfold C; rw [hP (fun J => v ∈ J)]
    exact_mod_cast he
  refine ⟨_,inferInstance,inferInstance,⟨C,hsize,hd⟩,Fintype.card_fin _,fun i => ?_⟩
  rw [Fold.joint,← hl,intEvent,← hP]
  congr 1; ext k
  simp [C,MeetsBoth,Finset.Nonempty]

namespace Raised

lemma adjust (h : Raised b G H r) (s d : ℕ) : 3*s+d+(b-3)*s = b*s+d := by
  have he : 3+(b-3) = b := by have := h.base; omega
  rw [add_right_comm,← add_mul,he]

theorem tight (h : Raised b G H r) (ht : ∀ v, TriangleAt G v) (hs : 1 ≤ s) :
    Occurs H (r a) (r ∘ u) s (b*s) z ↔ Occurs G a u s (3*s) z := by
  rw [h.covered.tight hs,(covered_three G ht).tight hs]
  exact h.int a u hs z

theorem minimum (h : Raised b G H r) (ht : ∀ v, TriangleAt G v) (hs : 1 ≤ s)
    {P : Prop} [Decidable P] (hm : LeastPalette G a u s z (if P then 3*s else 3*s+1)) :
    LeastPalette H (r a) (r ∘ u) s z (if P then b*s else b*s+1) := by
  have hl (n) (hn : Occurs H (r a) (r ∘ u) s n z) : b*s ≤ n := by
    obtain ⟨Ω,_,_,f,rfl,-⟩ := hn
    exact h.covered.fold_lower (r a) f
  split
  · next hp =>
      rw [ite_eq_left hp] at hm
      exact ⟨(h.tight ht hs).mpr hm.1,hl⟩
  · next hp =>
      rw [ite_eq_right hp] at hm
      refine ⟨(h.adjust s 1) ▸ h.lift hm.1,fun n hn => ?_⟩
      have he : n ≠ b*s := fun he => by
        have := hm.2 _ ((h.tight ht hs).mp (he ▸ hn))
        omega
      have := hl n hn
      omega

theorem folds [Nonempty V] (h : Raised b G H r) (hs : 1 ≤ s)
    {P : Prop} [Decidable P] (hm : LeastFold G s (if P then 3*s else 3*s+1)) :
    LeastFold H s (if P then b*s else b*s+1) := by
  obtain ⟨v⟩ := h.connected.nonempty
  have hl (n) (hn : HasFold H s n) : b*s ≤ n := by
    obtain ⟨Ω,_,rfl,⟨f⟩⟩ := hn
    exact h.covered.fold_lower v f
  have back (hn : HasFold H s (b*s)) : HasFold G s (3*s) := by
    obtain ⟨l⟩ := hasFold_mul_iff.mp hn
    obtain ⟨f,_⟩ := h.same.intDown s hs l
    exact hasFold_mul_iff.mpr ⟨f⟩
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨z,hz⟩ := (hasFold_iff G a (fun _ : Unit => a) _ _).mp hm.1
  have hlift := h.lift hz
  refine ⟨(hasFold_iff H (r a) (r ∘ fun _ : Unit => a) _ _).mpr ⟨z,?_⟩,fun n hn => ?_⟩
  · have e : 3*s + (b-3)*s = b*s := by simpa using h.adjust s 0
    split
    · next hp => rw [ite_eq_left hp,e] at hlift; exact hlift
    · next hp => rw [ite_eq_right hp,h.adjust] at hlift; exact hlift
  · split
    · exact hl n hn
    · next hp =>
      rw [ite_eq_right hp] at hm
      have he : n ≠ b*s := fun he => by have := hm.2 _ (back (he ▸ hn)); omega
      have := hl n hn
      omega

end Raised
theorem prescribed_folds_high (b : ℕ) (hb : 3 ≤ b) (D : AddSubmonoid ℕ) (hn : ∃ s ∈ D, 0 < s)
    [DecidablePred (fun s => s ∈ D)] :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      H.Connected ∧ Covered H b ∧ fracChromaticNumber H = b ∧ DegLE H (degreeCap b) ∧
      ∀ s : ℕ, 1 ≤ s → LeastFold H s (if s ∈ D then b*s else b*s+1) := by
  obtain ⟨V,j,k,G,hc,ht,hχ,hd,hf⟩ := prescribed_folds D hn
  let _ := hc.nonempty
  obtain ⟨U,j',k',H,r,h⟩ := raise_base G b hb hc ht hd
  exact ⟨U,j',k',H,h.connected,h.covered,h.chi hχ,h.degree,fun s hs => h.folds hs (hf s)⟩

lemma proper_spectrum_degree {D : AddSubmonoid ℕ} [DecidablePred (fun s => s ∈ D)]
    (hD : D ≠ ⊤) (hχ : fracChromaticNumber G = b)
    (hf : ∀ s : ℕ, 1 ≤ s → LeastFold G s (if s ∈ D then b*s else b*s+1)) :
    ¬ DegLE G b := by
  have h1 : 1 ∉ D := by
    intro he
    apply hD; apply top_unique
    intro n _
    simpa using D.nsmul_mem he n
  intro hd
  have h := hf 1 (by decide)
  rw [ite_eq_right h1] at h
  have := h.2 _ (hasFold_mul_iff.mpr (Sharp.scale_one hχ (Or.inr hd)))
  omega

/-- The marked version at higher bases, including every hole in the slope cone. -/
theorem MonoidModel.higher {S : AddSubmonoid (ℕ × (Fin m → ℕ))}
    {u : Fin m → V} (h : MonoidModel S G a u) (b : ℕ) (hb : 3 ≤ b) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (r : V → U),
      Raised b G H r ∧ fracChromaticNumber H = b ∧
      (∀ x : Fin m → ℝ, x ∈ convexHull ℝ (slopes S) ↔
        ∃ g : FracColoring H, g.weight = b ∧ ∀ i, eventMass g.w {r a} {r (u i)} = x i) ∧
      (∀ s : ℕ, 1 ≤ s → ∀ z, (s,z) ∈ S ↔ Occurs H (r a) (r ∘ u) s (b*s) z) ∧
      ∀ x ∈ convexHull ℝ (slopes S), ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ,
        (∀ i, Near (s * x i) (z i)) → ∀ [Decidable ((s,z) ∈ S)],
          LeastPalette H (r a) (r ∘ u) s z (if (s,z) ∈ S then b*s else b*s+1) := by
  obtain ⟨U,j,k,H,r,h'⟩ := raise_base G b hb h.rounds.connected h.rounds.triangles h.degree
  refine ⟨U,j,k,H,r,h',h'.chi h.chi,fun x => ?_,fun s hs z => ?_,fun x hx s hs z hz _ =>
    h'.minimum h.rounds.triangles hs (h.minimum hx s z hz)⟩
  · rw [← h.face]; exact (h'.real a u x).symm
  · exact (h.tight (s,z)).trans (h'.tight h.rounds.triangles hs).symm

open Sharp in
theorem half_high (b : ℕ) (hb : 3 ≤ b) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (a v : U),
      H.Connected ∧ Covered H b ∧ fracChromaticNumber H = b ∧
      DegLE H (degreeCap b) ∧ ¬ DegLE H b ∧ (H.neighborSet a).ncard = b-1 ∧
      (H.neighborSet v).ncard = b-1 ∧ ¬ H.Adj a v ∧
      DegLE (joinAB H {a} {v}) (degreeCap b) ∧
      ∀ f : FracColoring H, f.weight = b → eventMass f.w {a} {v} = 1/2 := by
  obtain ⟨U,j,k,H,a,u,hc,hK,hd,-,ha,hu,hχ,hR,-⟩ := Direct.transfer_high halfSys b hb
  obtain ⟨-,hna,hv,hj⟩ := hu 0
  have he : fracChromaticNumber H = b := hχ _ _ _ _ half_meets
  have hforce (f : FracColoring H) (hf : f.weight = b) :
      eventMass f.w {a} {u 0} = 1/2 := by
    obtain ⟨Ω,_,p,σ,h,hx⟩ := (hR _).mp ⟨f,hf,fun _ => rfl⟩
    exact (hx 0).symm.trans (half_forced h)
  exact ⟨U,j,k,H,a,u 0,hc,hK,he,hd,(half_needs he _ _ hforce).2.1,ha,hv,hna,hj,hforce⟩

/-- A connected witness for both bounds at base three. -/
theorem sharp_three :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (a v : U),
      H.Connected ∧ Covered H 3 ∧ fracChromaticNumber H = 3 ∧
      DegLE H 4 ∧ ¬ DegLE H 3 ∧ (H.neighborSet a).ncard = 2 ∧
      (H.neighborSet v).ncard = 2 ∧ ¬ H.Adj a v ∧ DegLE (joinAB H {a} {v}) 4 ∧
      ∀ f : FracColoring H, f.weight = 3 → eventMass f.w {a} {v} = 1/2 := by
  have he : 1 = Nat.sqrt (3-1) := Nat.eq_sqrt.mpr (by decide)
  have hd : degreeCap 3 = 4 := by rw [degreeCap,side,← he]
  simpa only [hd,Nat.cast_ofNat] using half_high 3 (by decide)

/-- A connected witness for both bounds at base four. -/
theorem sharp_four :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (a v : U),
      H.Connected ∧ Covered H 4 ∧ fracChromaticNumber H = 4 ∧
      DegLE H 5 ∧ ¬ DegLE H 4 ∧ (H.neighborSet a).ncard = 3 ∧
      (H.neighborSet v).ncard = 3 ∧ ¬ H.Adj a v ∧ DegLE (joinAB H {a} {v}) 5 ∧
      ∀ f : FracColoring H, f.weight = 4 → eventMass f.w {a} {v} = 1/2 := by
  simpa only [Direct.cap_four,Nat.cast_ofNat] using half_high 4 (by decide)

end FracDenom
