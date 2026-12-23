/-
The weakest admitted intersection, whatever its value, is
the exact threshold tested after adding one leaf.
-/
import FracDenom.TableLeaf

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing Critical Two
variable {V : Type} {G : SimpleGraph V} {x y : V} {s n t r g d : ℕ} {f : ℕ → ℕ}

theorem pair_orbit (G : SimpleGraph V) (x y : V) (X Y : Palette n s) :
    PairSets G x y s X.val Y.val ↔ pairCount G x y s n (X.val ∩ Y.val).card := by
  rw [PairSets.iff X.property Y.property,Fintype.card_fin]

theorem fill (hn : 3*s ≤ n) {X Y : Palette n s} (h : Apart r X Y) :
    ∃ Z : Palette n s, Disjoint Z.val X.val ∧ (Z.val ∩ Y.val).card = r := by
  have hr : r ≤ s := h.trans ((card_le_card sdiff_subset).trans_eq Y.property)
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq h
  obtain ⟨A,hx,hy⟩ := spare hn X Y
  obtain ⟨B,hb,he⟩ := exists_subset_card_eq ((Nat.sub_le s r).trans_eq A.property.symm)
  have h₁ : T ⊆ Y.val := ht.trans sdiff_subset
  have h₂ : Disjoint T X.val := disjoint_left.mpr fun _ e => (mem_sdiff.mp (ht e)).2
  have hh : Disjoint B Y.val := hy.mono_left hb
  have hu : (T ∪ B).card = s := by
    rw [card_union_of_disjoint (hh.mono_right h₁).symm,hc,he,Nat.add_sub_of_le hr]
  refine ⟨⟨T ∪ B,hu⟩,disjoint_union_left.mpr ⟨h₂,hx.mono_left hb⟩,?_⟩
  change ((T ∪ B) ∩ Y.val).card = _
  rw [union_inter_distrib_right,inter_eq_left.mpr h₁,disjoint_iff_inter_eq_empty.mp hh,
    union_empty,hc]

theorem threshold_of (hb : Basis f)
    (fits : ∃ z, pairCount G x y t (f t) z)
    (fails : ¬pairCount G x y t (f t) 0)
    (rest : ∀ s n, f s ≤ n → (s ≠ t ∨ f s < n) → pairCount G x y s n 0) :
    ∃ r, 0 < r ∧ r ≤ t ∧ Test (leaf G x) (marks none (some y)) f t
      (fun X => Apart r (X false) (X true)) := by
  classical
  let r := Nat.find fits
  have hr : pairCount G x y t (f t) r := Nat.find_spec fits
  have hp : 0 < r := Nat.pos_of_ne_zero fun e => fails
    (by rwa [e] at hr)
  refine ⟨r,hp,hr.bounded (),?_,?_⟩
  · intro X
    rw [support_pair]
    change PairSets (leaf G x) none (some y) t _ _ ↔ _
    rw [leaf_lists]
    constructor
    · rintro ⟨Z,hz,hu⟩
      have hl := Nat.find_min' fits ((pair_orbit ..).mp hu)
      exact hl.trans (card_le_card (fun c hc =>
        mem_sdiff.mpr ⟨(mem_inter.mp hc).2,disjoint_left.mp hz (mem_inter.mp hc).1⟩))
    intro e
    obtain ⟨Z,hz,hu⟩ := fill (hb.room t) e
    exact ⟨Z,hz,(pair_orbit ..).mpr (by rw [hu]; exact hr)⟩
  intro s n hn he X
  rw [support_pair]
  change PairSets (leaf G x) none (some y) s _ _
  rw [leaf_lists]
  obtain ⟨Z,hz,hu⟩ := spare ((hb.room s).trans hn) (X false) (X true)
  refine ⟨Z,hz,(pair_orbit ..).mpr ?_⟩
  rw [disjoint_iff_inter_eq_empty.mp hu,card_empty]
  exact rest s n hn he

theorem threshold (h : Tests G x y f (fun _ => 0) {t}) (hb : Basis f) :
    ∃ r, 0 < r ∧ r ≤ t ∧ Test (leaf G x) (marks none (some y)) f t
      (fun X => Apart r (X false) (X true)) := by
  refine threshold_of hb (h.fits t) (h.fails t (mem_singleton_self _)) ?_
  intro s n hn he
  rcases he with he | he
  · exact Occurs.pad (h.free s (mt mem_singleton.mp he) _ (Nat.zero_le _)) hn
  exact Occurs.pad (h.extra s) he

end FracDenom.Interpolation
