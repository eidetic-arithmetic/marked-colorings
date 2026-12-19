/-
Two proper colorings suffice to extend arbitrary prescribed horizontal
and vertical symbol sets. Reserve the common part for one coloring
and both differences for the other.
-/
import FracDenom.BoardSignals

open Finset

namespace FracDenom.Board.Tile

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def same : Pin → Fin 3 :=
  ![0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 2, 1, 0, 0,
   0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 2, 1, 0, 0,
   0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 2, 1, 0, 0,
   0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 0, 0, 2, 1, 1, 1, 1, 2, 0, 0, 2, 1,
   1, 2, 0, 1, 1, 0, 2, 2, 2, 1, 2, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0,
   2, 2, 2, 1, 2, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 2, 2, 2, 0, 1,
   1, 0, 2, 2, 0, 1, 2, 2, 1, 0, 0, 0, 2, 1, 2, 1, 1, 2, 2, 0, 0, 1,
   2, 0, 1, 0, 1, 2, 2, 1, 1, 2]

private def diff : Pin → Fin 3 :=
  ![0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 2, 1, 0, 0,
   1, 2, 0, 0, 2, 1, 1, 1, 1, 2, 0, 0, 2, 1, 1, 1, 2, 0, 0, 2, 1, 1,
   0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 0, 0, 2, 1, 1,
   1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1, 1, 0, 2, 2, 2, 2, 0, 1, 1, 0, 2,
   2, 1, 2, 0, 0, 2, 1, 1, 1, 0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2, 2, 1,
   0, 0, 0, 1, 2, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 2, 2, 2, 2, 0, 1,
   1, 0, 2, 2, 2, 0, 1, 1, 0, 2, 2, 2, 2, 2, 1, 0, 0, 1, 0, 2, 1, 0,
   1, 0, 1, 2, 1, 2, 0, 2, 1, 2]

private lemma proper {o : Op} {u v : Pin} (h : (graph o).Adj u v) :
    (same u = same v → o = .conflict) ∧ (diff u = diff v → o = .tie) := by
  have test (k : Op) :
      (edges k).all (fun e => (same e.1 != same e.2 || decide (k = .conflict)) &&
        (diff e.1 != diff e.2 || decide (k = .tie))) := by
    cases k <;> decide +kernel
  have a := List.all_eq_true.mp (test o)
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at a
  rcases h.2 with h | h
  · exact ⟨fun he => (a _ h).1.resolve_left (not_ne_iff.mpr he),
      fun he => (a _ h).2.resolve_left (not_ne_iff.mpr he)⟩
  · exact ⟨fun he => (a _ h).1.resolve_left (not_ne_iff.mpr he.symm),
      fun he => (a _ h).2.resolve_left (not_ne_iff.mpr he.symm)⟩

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ} {o : Op}

private lemma split_palette (n : Fintype.card Ω = 3 * s) {a b : Finset Ω}
    (ha : a.card = s) (hb : b.card = s) :
    let t := (a ∩ b).card
    ∃ E D : Fin 3 → Finset Ω,
      (∀ i, (E i).card = t) ∧ (∀ j, (D j).card = s - t) ∧
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ (∀ i j, Disjoint (E i) (D j)) ∧
      E 0 ∪ D 1 = a ∧ E 0 ∪ D 0 = b := by
  intro t
  let R := univ \ (a ∪ b)
  have ht : t ≤ s := (card_le_card inter_subset_left).trans_eq ha
  have kr : R.card = s + t := by
    rw [show R = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ, n]
    have h := card_union_add_card_inter a b
    unfold t
    omega
  obtain ⟨p,hp,cp⟩ := exists_subset_card_eq (show t ≤ R.card by omega)
  have k1 : (R \ p).card = s := by rw [card_sdiff_of_subset hp, cp, kr]; omega
  obtain ⟨q,hq,cq⟩ := exists_subset_card_eq (show t ≤ (R \ p).card by omega)
  have k2 : ((R \ p) \ q).card = s - t := by rw [card_sdiff_of_subset hq, cq, k1]
  have da : (a \ b).card = s - t := by
    rw [card_sdiff]; simp [ha, t, inter_comm]
  have db : (b \ a).card = s - t := by
    rw [card_sdiff]; simp [hb, t]
  refine ⟨![a ∩ b,p,q], ![b \ a, a \ b, (R \ p) \ q], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · rfl
    · exact cp
    · exact cq
  · intro i; fin_cases i
    · exact db
    · exact da
    · exact k2
  all_goals
    have pp (w : Ω) (h : w ∈ p) : w ∉ a ∧ w ∉ b := by
      simpa [R] using hp h
    have qq (w : Ω) (h : w ∈ q) : (w ∉ a ∧ w ∉ b) ∧ w ∉ p := by
      simpa [R] using hq h
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Finset.disjoint_left] <;> grind
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Finset.disjoint_left,R] <;> grind
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Finset.disjoint_left,R] <;> grind
  · ext; simp
  · ext; simp; tauto

theorem extend (n : Fintype.card Ω = 3 * s) {a b : Finset Ω}
    (ha : a.card = s) (hb : b.card = s) (h : Fits o a b) :
    ∃ f : Fold (graph o) Ω s, f.colors H = a ∧ f.colors V = b := by
  obtain ⟨E,D,hE,hD,e,d,ed,he,hd⟩ := split_palette n ha hb
  let C (v : Pin) := E (same v) ∪ D (diff v)
  have sz (v : Pin) : (C v).card = s := by
    have ht : (a ∩ b).card ≤ s := (card_le_card inter_subset_left).trans_eq ha
    rw [show C v = _ from rfl, card_union_of_disjoint (ed _ _), hE, hD]
    omega
  have sep : ∀ ⦃u v⦄, (graph o).Adj u v → Disjoint (C u) (C v) := by
    intro u v huv
    obtain ⟨x,y⟩ := proper huv
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, ed _ _⟩,
      disjoint_union_right.mpr ⟨(ed _ _).symm, ?_⟩⟩
    · by_cases heq : same u = same v
      · have hw : E (same u) = ∅ := card_eq_zero.mp ((hE _).trans
          (congrArg Finset.card (disjoint_iff_inter_eq_empty.mp (h.2 (x heq)))))
        simp [hw]
      exact e _ _ heq
    · by_cases heq : diff u = diff v
      · have hw : D (diff u) = ∅ := by
          apply card_eq_zero.mp
          rw [hD, h.1 (y heq), inter_self, hb, Nat.sub_self]
        simp [hw]
      exact d _ _ heq
  exact ⟨⟨C,sz,sep⟩,he,hd⟩

theorem link {o' : Op} (n : Fintype.card Ω = 3 * s)
    (f : Fold (graph o) Ω s) (g : Fold (graph o') Ω s) (d : Bool)
    (h : ∀ i, Disjoint (f.colors (pin d true i)) (g.colors (pin d false i))) :
    f.colors (send d) = g.colors (send d) := by
  have a := h 0
  have b := h 1
  rw [outgoing f n] at a b
  obtain ⟨c,e,k⟩ := incoming g d
  rw [cross g n d]
  exact third n (f.size _) (g.size _) (g.size _) (g.size _) a b c e k

theorem link_of_eq {o' : Op} (n : Fintype.card Ω = 3 * s)
    (f : Fold (graph o) Ω s) (g : Fold (graph o') Ω s) (d : Bool)
    (h : f.colors (send d) = g.colors (send d)) (i : Fin 2) :
    Disjoint (f.colors (pin d true i)) (g.colors (pin d false i)) := by
  rw [outgoing f n, h, cross g n]
  obtain ⟨a,b,_⟩ := incoming g d
  fin_cases i
  · exact a
  · exact b

end FracDenom.Board.Tile
