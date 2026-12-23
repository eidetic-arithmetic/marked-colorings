/-
Sharp at every order and every prescribed number of distinct
marks from two up to the full order.
-/
import FracDenom.ExcessStar

open Finset SimpleGraph
namespace FracDenom.Excess
open Tables Tables.Across

namespace Star

variable {s l t m : ℕ}

def spoke (h : s ≤ t) (i : Fin s) : V l t := .inl (Fin.castLE h i)

theorem no_word (h : s ≤ t) (hp : 0 < s ∨ l = 0) {A : Finset (Fin (s+l))}
    {F : Fold (graph l t) (Colors s l) (s+l)}
    (hf : ∀ i, F.colors (.inl i) = short s l i)
    (ht : F.colors (tip l t) = last s l A) {S : Finset (V l t)}
    (hu : tip l t ∈ S) (hv : ∀ i, spoke h i ∈ S) :
    data (F.colors ∘ (Subtype.val : S → V l t)) (side ∘ Subtype.val) = 0 := by
  rw [data,hist,card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro o ho
  have hm := (pattern ..).mp (mem_filter.mp ho).2
  have ha := hm ⟨tip l t,hu⟩
  have ha' : side (tip l t) = true := by simp [side,tip]
  change o ∈ turn side F.colors (tip l t) at ha
  rw [turn,ite_eq_left ha',ht] at ha
  have hb (i : Fin s) : o ∈ short s l (Fin.castLE h i) := by
    have := hm ⟨spoke h i,hv i⟩
    simpa [turn,spoke,side,hf] using this
  rcases o with (i|i)|i
  · simpa [short,omitAt,i.isLt] using hb i
  · simp [last] at ha
  · rcases hp with hp|rfl
    · simpa [short] using hb ⟨0,hp⟩
    by_cases h₀ : s = 0
    · have := i.isLt; omega
    simpa [short] using hb ⟨0,by omega⟩

theorem realize (h : s ≤ t) (hp : 0 < s ∨ l = 0)
    (hl : s+1 ≤ m) (hu : m ≤ Fintype.card (V l t)) :
    ∃ (T : SimpleGraph (V l t)) (S : Finset (V l t)) (x : Record S),
      T.IsTree ∧ S.card = m ∧ Atom (laws T Subtype.val) x ∧
      x.1 = s+l ∧ Across.size x = 2*x.1+1 := by
  let U := insert (tip l t) (univ.image (spoke (l := l) h))
  have hs : U.card ≤ m := (card_insert_le ..).trans
    ((Nat.add_le_add_right (card_image_le.trans_eq (by simp)) _).trans hl)
  obtain ⟨S,hi,hS⟩ := exists_superset_card_eq hs hu
  have hx : tip l t ∈ S := hi (mem_insert_self ..)
  have hy (i : Fin s) : spoke h i ∈ S :=
    hi (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨F,hf,A,ht⟩ := paint s l t
  obtain ⟨T,hT,hc⟩ := (connected l t).exists_isTree_le
  let Y := F.pull (H := T) id (fun _ _ e => hT e)
  let a : S → V l t := Subtype.val
  let x : Record S := (s+l, data (F.colors ∘ a))
  have hg : x ∈ laws T a := (Across.named _).mpr ⟨Y,fun _ => rfl⟩
  have hh : Across.size x = 2*x.1+1 := (data_total _).trans (palette s l)
  obtain ⟨j,hj⟩ := neighbor hc.1 (by simp [V]; omega) (root l t)
  have hb : Alternates T side := fun _ _ e => bipartite _ _ (hT e)
  exact ⟨T,S,x,hc,hS,atom hc.1 hj hb hg hh (no_word h hp hf ht hx hy),rfl,hh⟩

end Star

theorem sharp (N m : ℕ) (hm : 2 ≤ m) (hn : m ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (S : Finset V) (x : Record S),
      G.IsTree ∧ Fintype.card V = N ∧ S.card = m ∧ Atom (laws G Subtype.val) x ∧
      x.1 = limit N m ∧ Across.size x = 2*x.1+1 := by
  let s := min (m-1) (N-2)
  let l := (N-s-2)/2
  let t := N-(2*l+2)
  have h : s ≤ t := by unfold t l s; omega
  have he : Fintype.card (Star.V l t) = N := by simp [Star.V]; unfold t l s; omega
  have hp : 0 < s ∨ l = 0 := by unfold l s; omega
  obtain ⟨T,S,x,hT,hS,hx,hl,hu⟩ := Star.realize h hp
    (show s+1 ≤ m by unfold s; omega) (hn.trans_eq he.symm)
  refine ⟨_,_,_,T,S,x,hT,he,hS,hx,hl.trans ?_,hu⟩
  unfold limit slope l s
  omega

end FracDenom.Excess
