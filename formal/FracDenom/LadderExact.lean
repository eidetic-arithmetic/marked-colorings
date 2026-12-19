/-
The complete uniform intersection test at every price. The signal
is imposed on every short rung using the original named symbols.
-/
import FracDenom.LadderSignal
import FracDenom.LadderChoice

open Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned Port)

variable {D k d s a : ℕ} {Ω V : Type} [DecidableEq Ω] [Fintype Ω]
    {G : SimpleGraph V} {t : Slots V}

theorem available (ht : Assigned G t) (f : Fold G Ω s) (hn : Fintype.card Ω = 2*k+d)
    (hs : s+a = k) (v : V) (p : Port) :
    ∃ A : Finset Ω, 2*a ≤ A.card ∧ Disjoint A (f.colors v) ∧
      ∀ w, G.Adj v w → t v w = p → Disjoint A (f.colors w) := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, ∀ w, G.Adj v w → t v w = p → w = x := by
    by_cases h : ∃ w, G.Adj v w ∧ t v w = p
    · obtain ⟨x,e,rfl⟩ := h
      exact ⟨x,fun w he => ht v w x he e⟩
    exact ⟨v,fun w e h' => (h ⟨w,e,h'⟩).elim⟩
  let S := f.colors v ∪ f.colors x
  have hh := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ,hn] at hh
  have he : S.card ≤ 2*s := (card_union_le ..).trans (by rw [f.size,f.size]; omega)
  have hg : Disjoint (univ \ S) S := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  obtain ⟨ha,hb⟩ := disjoint_union_right.mp hg
  exact ⟨_,by omega,ha,fun w e h => by rw [hx w e h]; exact hb⟩

theorem realize (ht : Assigned G t) (f : Fold G Ω s) (hn : Fintype.card Ω = 2*k+d)
    (hs : s ≤ k) (ha : k ≤ s+D*d) (hb : s ≤ (2*D+1)*d) :
    ∃ F : Fold (net D G t) Ω k, ∀ v i, i ≤ 3*D → core (cell F v) i = f.colors v := by
  choose A hA h₁ h₂ using available ht f hn (by omega : s+(k-s) = k)
  obtain ⟨E,hE,hc,he,hw⟩ := two_matchings ht A hA
  have ht' (v p) : Disjoint (E v p) (f.colors v) := (h₁ v p).mono_left (hE _ _)
  have hS (v) : (f.colors v).card+(k-s) = k := by rw [f.size]; omega
  have hB (v) : (f.colors v).card ≤ (2*D+1)*d := by rw [f.size]; exact hb
  choose C hc' hcore using fun v =>
    frame (E v) (hS v) (by omega : k-s ≤ D*d) (hB v) hn (hc v) (ht' v) (he v)
  have edge {v w} (e : G.Adj v w) : Disjoint (E v (t v w)) (f.colors w) :=
    (h₂ _ _ _ e rfl).mono_left (hE _ _)
  have sep (x y : Site D V) (e : (net D G t).Adj x y) :
      Disjoint ((C x.1).colors x.2) ((C y.1).colors y.2) := by
    rcases e with ⟨e,h⟩|⟨e,hx,hy⟩
    · rw [e]; exact (C _).separate h
    rw [hx,hy,hc',hc']
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨f.separate e,(edge e.symm).symm⟩,
       disjoint_union_right.mpr ⟨edge e,hw _ _ e⟩⟩
  exact ⟨⟨fun x => (C x.1).colors x.2,fun x => (C x.1).size _,sep⟩,hcore⟩

theorem prescription [Nonempty V] (hd : 0 < D) (ht : Assigned G t)
    (hn : Fintype.card Ω = 2*k+d) (X : V → Finset Ω) (hx : ∀ v, (X v).card = s) :
    (∃ F : Fold (net D G t) Ω k, ∀ v i, i ≤ 3*D → core (cell F v) i = X v) ↔
    s ≤ k ∧ k ≤ s+D*d ∧ s ≤ (2*D+1)*d ∧ ∀ v w, G.Adj v w → Disjoint (X v) (X w) := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    have h : 0 < 3*D := by omega
    have he : (core (cell F v) 0).card = s := by rw [hF v _ h.le,hx]
    have hs : s ≤ k := he.symm.le.trans ((card_le_card inter_subset_left).trans_eq ((cell F v).size _))
    have hr (u) : read F u = X u := by unfold read; rw [hF u _ h.le,hF u _ le_rfl,inter_self]
    have hl := core_size (cell F v) hn h.le
    have hu := (card_le_card (subset_union_left.trans (inside (cell F v) h))).trans
      (outside_size (cell F v) hn h)
    refine ⟨hs,by omega,by omega,fun x y e => ?_⟩
    rw [← hr x,← hr y]
    exact separate F e
  rintro ⟨hs,ha,hb,he⟩
  exact realize ht ⟨X,hx,he⟩ hn hs ha hb

end FracDenom.Ladder
