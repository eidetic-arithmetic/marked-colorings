/-
Extend over the sets missing a specified letter by comparing their predecessors.
-/
import FracDenom.MedianCells

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω α : Type} [DecidableEq Ω] [DecidableEq α] {s t : ℕ} {d : α} {H K T : Finset α}
variable {X Y Z : Cell α s} {U : Cell α s → Finset Ω} {P Q : Cell α s → List Ω}

structure Wider (U : Cell α s → Finset Ω) (H : Finset α) (d : α)
    (P Q : Cell α s → List Ω) : Prop where
  clean : ∀ X, Clean (Q X)
  old : ∀ X : Cell α s, d ∈ X.val → Q X = P X
  reach : ∀ X : Cell α s, H ⊆ X.val → d ∉ X.val → ∀ Y : Cell α s,
    insert d H ⊆ Y.val → Y.val ⊆ insert d X.val → Match (U X) (U Y) (Q X) (P Y)

theorem widen (f : Flat U) (c : Closed U (insert d H) P) (hh : H.card < s) (hd : d ∉ H) :
    ∃ Q, Wider U H d P Q := by
  have aux (X : Cell α s) : ∃ q, Clean q ∧ (d ∈ X.val → q = P X) ∧
      (H ⊆ X.val → d ∉ X.val → ∀ Y : Cell α s,
        insert d H ⊆ Y.val → Y.val ⊆ insert d X.val → Match (U X) (U Y) q (P Y)) := by
    by_cases he : H ⊆ X.val ∧ d ∉ X.val
    · have ht : (insert d X.val).card = s+1 := by rw [card_insert_of_notMem he.2,X.property]
      obtain ⟨A,ha⟩ := f.up _ ht
      have hs := ha X (subset_insert ..)
      obtain ⟨Z,hz,hz',hv⟩ := exists_subsuperset_card_eq (insert_subset_insert d he.1)
        (show (insert d H).card ≤ s by rw [card_insert_of_notMem hd]; omega) (by omega)
      let W : Cell α s := ⟨Z,hv⟩
      obtain ⟨q,hq,hm⟩ := (ha W hz').transfer hs (c.clean W)
      refine ⟨q,hq,fun h => (he.2 h).elim,?_⟩
      intro _ _ Y hy hy'
      exact triangle hs (ha W hz') (ha Y hy') hq (c.clean Y) hm.symm
        (c.glue hz hy ht hz' hy')
    exact ⟨_,c.clean X,fun _ => rfl,fun hx hn => (he ⟨hx,hn⟩).elim⟩
  choose Q hq ho hr using aux
  exact ⟨Q,hq,ho,hr⟩

theorem Wider.fresh (w : Wider U H d P Q) (f : Flat U)
    (hx : H ⊆ X.val) (hy : H ⊆ Y.val) (hn : d ∉ X.val) (hn' : d ∉ Y.val)
    (h : X.val ⊆ T) (g : Y.val ⊆ T) (ht : T.card = s+1) (hh : H.card < s) :
    Match (U X) (U Y) (Q X) (Q Y) := by
  obtain ⟨K,hk,hk',hk'',he⟩ := common_lower hx hy h g ht hh
  have hm : (insert d K).card = s :=
    (card_insert_of_notMem (show d ∉ K from fun e => hn (hk' e))).trans he
  let Z : Cell α s := ⟨insert d K,hm⟩
  obtain ⟨A,ha⟩ := f.down K he
  have h0 : insert d H ⊆ Z.val := insert_subset_insert d hk
  have h1 := w.reach X hx hn Z h0 (insert_subset_insert d hk')
  have h2 := w.reach Y hy hn' Z h0 (insert_subset_insert d hk'')
  exact triangle (ha X hk') (ha Z (subset_insert ..)) (ha Y hk'')
    (w.clean X) (w.clean Y) h1 h2.symm

end FracDenom.Median
