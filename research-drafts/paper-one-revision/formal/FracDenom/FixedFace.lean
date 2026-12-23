/-
Adding constraints at the same vertices. To check inclusion of the
entire weight-b face it suffices to check literal folds at bounded
scales, even when an optimal coloring can overcover a vertex.
-/
import FracDenom.NoSlack
import FracDenom.Words

open Finset SimpleGraph
namespace FracDenom
variable {V Ω : Type} {G H : SimpleGraph V} {s b : ℕ}

/-- Every given set of symbols remains legal on the same vertex set. -/
def PreservesSets (G H : SimpleGraph V) (Ω : Type) (s : ℕ) : Prop :=
  ∀ f : Fold G Ω s, ∀ ⦃x y⦄, H.Adj x y → Disjoint (f.colors x) (f.colors y)

variable [Fintype V] [DecidableEq V]

/-- Preservation uses the original independent-set coordinates, including
those receiving zero weight. -/
structure PreservesFace (G H : SimpleGraph V) (b : ℕ) : Prop where
  real : ∀ f : FracColoring G, f.weight = (b : ℝ) →
    ∃ g : FracColoring H, g.w = f.w
  int : ∀ s, ∀ l : IntColoring G b s, ∃ m : IntColoring H b s, m.w = l.w
  fold : ∀ (Ω : Type) [Fintype Ω] (s), Fintype.card Ω = b*s → PreservesSets G H Ω s

theorem PreservesFace.mono (h : H ≤ G) (b : ℕ) : PreservesFace G H b := by
  have sub (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : H.IsIndepSet (I : Set V) :=
    fun _ hx _ hy ne e => hi hx hy ne (h e)
  exact ⟨fun f _ =>
    ⟨⟨f.w,f.nonneg,fun J hj => f.indep J (fun hg => hj (sub J hg)),f.cover⟩,rfl⟩,
    fun _ l => ⟨⟨l.w,fun J hj => sub J (l.indep J hj),l.total,l.cover⟩,rfl⟩,
    fun _ _ _ _ f _ _ e => f.separate (h e)⟩

theorem PreservesSets.multiset (hs : 0 < s) (h : PreservesSets G H (Fin (b*s)) s)
    (l : IntColoring G b s) {I : Finset V} (hi : l.w I ≠ 0) : H.IsIndepSet (I : Set V) := by
  obtain ⟨J,C,hJ,hc,hd,-,hm⟩ := l.list
  rw [← hJ,hist] at hi
  obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
  have he := (mem_filter.mp ho).2
  obtain ⟨f,hf⟩ := Fold.trim_keep C hc hd {o} (by simpa)
  have hiff (x) : o ∈ f.colors x ↔ x ∈ I := by
    rw [hf o (mem_singleton_self _) x,hm,he]
  intro x hx y hy _ e
  exact disjoint_left.mp (h f e) ((hiff _).mpr hx) ((hiff _).mpr hy)

lemma compatible_fold
    (h : ∀ f : FracColoring G, f.weight = (b : ℝ) → ∀ I : Finset V, ¬ H.IsIndepSet (I : Set V) → f.w I = 0)
    [Fintype Ω] (hn : Fintype.card Ω = b*s) : PreservesSets G H Ω s := by
  classical
  intro f x y e
  by_cases hs : 0 < s
  · let l := f.toInt hn
    have hw := l.toFrac_weight hs
    rw [Finset.disjoint_left]
    intro o hx hy
    have hbad : ¬ H.IsIndepSet (f.cls o : Set V) :=
      fun k => k ((f.mem_cls _ _).mpr hx) ((f.mem_cls _ _).mpr hy) e.ne e
    have hz := h _ hw _ hbad
    have hp : 0 < l.w (f.cls o) := by
      exact card_pos.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact (div_pos (show 0 < (l.w (f.cls o) : ℝ) by positivity)
      (show 0 < (s : ℝ) by positivity)).ne' hz
  · have hx : f.colors x = ∅ := card_eq_zero.mp (by rw [f.size]; omega)
    simp [hx]

theorem fixed_face_iff :
    PreservesFace G H (b+1) ↔
      ∀ s, 0 < s → s ≤ testBound (Fintype.card V) (b+1) →
        PreservesSets G H (Fin ((b+1)*s)) s := by
  constructor
  · exact fun h _ _ _ => h.fold _ _ (Fintype.card_fin _)
  · intro h
    have z (f : FracColoring G) (hf : f.weight = (b+1 : ℕ)) :
        ∀ I : Finset V, ¬ H.IsIndepSet (I : Set V) → f.w I = 0 := by
      intro I hi
      apply f.induction_on_scale hf (fun w _ => w I = 0) rfl
      intro k hk hb l _ _ y a hy t _
      have hz : l.w I = 0 := Classical.byContradiction fun hn => hi ((h k hk hb).multiset hk l hn)
      simp [hy,hz]
    refine ⟨fun f hf => ⟨⟨f.w,f.nonneg,z f hf,f.cover⟩,rfl⟩,?_,fun _ _ _ hn => compatible_fold z hn⟩
    intro s l
    refine ⟨⟨l.w,?_,l.total,l.cover⟩,rfl⟩
    intro I hi
    have hs : 0 < s := by
      have he := single_le_sum (f := l.w) (fun _ _ => Nat.zero_le _) (mem_univ I)
      rw [l.total] at he
      by_contra! hs
      rw [show (b+1)*s = 0 by rw [Nat.eq_zero_of_le_zero hs,mul_zero]] at he
      exact hi (Nat.eq_zero_of_le_zero he)
    exact (compatible_fold z (Fintype.card_fin _)).multiset hs l hi

theorem PreservesFace.of_real
    (h : ∀ f : FracColoring G, f.weight = (b+1 : ℕ) → ∃ g : FracColoring H, g.w = f.w) :
    PreservesFace G H (b+1) := by
  apply fixed_face_iff.mpr
  intro s _ _
  apply compatible_fold (b := b+1) _ (Fintype.card_fin _)
  intro f hf I hi
  obtain ⟨g,hg⟩ := h f hf
  rw [← hg]
  exact g.indep I hi

end FracDenom
