/-
Three conditions decide every finite prescription, with a common
real image and no further exceptional degree after the last request.
-/
import FracDenom.DiagramTail
import FracDenom.DiagramPrice

namespace FracDenom.Diagram

variable {m H : ℕ} {J : Type} {P : Finset J → Data m → Prop}

theorem finite_iff [Fintype J] (hh : 0 < H) :
    Table P H ↔ ∃ M : Family J m, Attainable M H ∧
      ∀ T p, Fits p → p.1 < H → (p ∈ M T ↔ P T p) := by
  constructor
  · intro h
    refine ⟨_,h.realize hh,fun T p hp hl => ?_⟩
    exact ⟨fun he => he.2 hl,fun he => ⟨hp,fun _ => he⟩⟩
  · rintro ⟨M,hM,he⟩
    refine ⟨fun T => (he T 0 (fun _ => le_rfl) hh).mp (M T).zero_mem,?_,?_⟩
    · intro T p q hp hq ep eq hl
      exact (he T _ (hp.add hq) hl).mp (AddSubmonoid.add_mem _
        ((he T _ hp ((Nat.le_add_right ..).trans_lt hl)).mpr ep)
        ((he T _ hq ((Nat.le_add_left ..).trans_lt hl)).mpr eq))
    · intro T U hu p hp hl ep
      exact (he _ _ hp hl).mp (hM.observable.regular.decreasing hu ((he _ _ hp hl).mpr ep))

variable (h : Table P H) {T : Finset J}

theorem Table.cube (hh : 0 < H) (T : Finset J) :
    convexHull ℝ (slopes (h.fill T)) = Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨p,hp,hs,rfl⟩
    have he : Fits p := hp.1
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      fun i => (div_le_one (by positivity : (0:ℝ) < p.1)).mpr (Nat.cast_le.mpr (he i))⟩
  · let A := Set.univ.pi (fun _ : Fin m => ({0,1} : Set ℝ))
    have ha : A ⊆ slopes (h.fill T) := by
      intro x hx
      let z (i : Fin m) := if x i = 0 then 0 else H
      have hz (i) : z i ≤ H := by unfold z; split <;> omega
      refine ⟨(H,z),h.tail T hz le_rfl,hh,funext fun i => ?_⟩
      have hi : x i = 0 ∨ x i = 1 := hx i (Set.mem_univ _)
      rcases hi with he|he <;> simp [slope,z,he,hh.ne']
    refine Set.Subset.trans ?_ (convexHull_mono ha)
    intro x hx
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair,segment_eq_Icc zero_le_one]
    exact ⟨hx.1 i,hx.2 i⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : Fin m → V}

theorem Table.common (hh : 0 < H) (e : Result (h.fill T) H G a b) :
    fracChromaticNumber G = 3 ∧ image3 G a b = Set.Icc 0 1 :=
  ⟨e.live_iff.mp ⟨(H,0),h.tail T (fun _ => Nat.zero_le _) le_rfl,hh⟩,
    e.face.trans (h.cube hh T)⟩

theorem Table.decision (e : Result (h.fill T) H G a b) {s : ℕ} (hs : 0 < s)
    {z : Fin m → ℕ} (hz : ∀ i, z i ≤ s) [Decidable (P T (s,z))] :
    LeastPalette G a (b) s z (if s < H ∧ ¬ P T (s,z) then 3*s+1 else 3*s) := by
  have low (n) (hn : Occurs G a b s n z) : 3*s ≤ n :=
    e.floor ((hasFold_iff G a b _ _).mpr ⟨_,hn⟩)
  split
  · rename_i hx
    refine ⟨e.spare _ 1 hs one_pos _ hz (Or.inl (by simpa using hx.1.le)),fun n hn => ?_⟩
    have he : n ≠ 3*s := fun eq => hx.2 (((e.exact _ _).mp (eq ▸ hn)).2 hx.1)
    have := low n hn
    omega
  · rename_i hx
    refine ⟨(e.exact _ _).mpr ⟨hz,fun ht => by_contra fun he => hx ⟨ht,he⟩⟩,low⟩

end FracDenom.Diagram
