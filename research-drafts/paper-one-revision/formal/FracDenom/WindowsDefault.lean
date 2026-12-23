/-
If typical values disagree across a simultaneous exchange,
two adjacent sensitive contexts witness a persistent pair.
-/
import FracDenom.WindowsTypical

open Finset
namespace FracDenom.Windows
open Palettes

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

variable [Fintype I] {d e : W}

theorem Typical.adjacent (l : Rule k c) (m : Wide n k) (h : Valid k R)
    (u : Typical c R d) (v : Typical c S e) (w : Move a b R S) (de : d ≠ e) :
    Persistent k c a b := by
  obtain ⟨U,r,rfl,rfl⟩ := w.source h
  obtain ⟨x,y,f⟩ := u
  obtain ⟨z,t,g⟩ := v
  choose i hi hix hiz using fun j => Farey.member (show 3 ≤ (U j).card by
    have := (m j).depth; have := (r j).size; omega) (x j) (z j)
  choose j hj hja hjb hjy hjt using fun q => (m q).fresh (show (U q).card ≤ k q+2 by
    have := (r q).size; omega) (a q) (b q) (y q) (t q)
  choose j' hj' hja' hjb' hjy' hjt' using fun q => (m q).fresh
    (show (insert (j q) (U q)).card ≤ k q+2 by
      have := (r q).size; have := card_insert_le (j q) (U q); omega)
    (a q) (b q) (y q) (t q)
  have hjj (q) : j' q ≠ j q ∧ j' q ∉ U q := by simpa using hj' q
  obtain ⟨X,hX⟩ := move (show In i U from hi) (show Away j U from hj)
  obtain ⟨Y,hY⟩ := move (show In i U from hi) (show Away j' U from fun q => (hjj q).2)
  apply l.persist m (hX.step r hja hjb) (hY.step r hja' hjb') w.sep
    (fun q => ⟨_,_,Farey.fork (hX q) (hY q) (hjj q).1.symm⟩)
  · exact fun he => de ((f (hX.under (fun q => (r q).left) hja) hix hjy).symm.trans
      (he.trans (g (hX.under (fun q => (r q).right) hjb) hiz hjt)))
  exact fun he => de ((f (hY.under (fun q => (r q).left) hja') hix hjy').symm.trans
    (he.trans (g (hY.under (fun q => (r q).right) hjb') hiz hjt')))

theorem uniform (l : Rule k c) (m : Wide n k) (hf : ∀ a b, ¬Persistent k c a b) :
    ∃ d, ∀ X, Valid k X → Typical c X d := by
  choose R _ hr using fun i => exists_subset_card_eq
    (show k i ≤ (univ : Finset (Fin (n i))).card by
      rw [card_univ,Fintype.card_fin]; have := m.space i; omega)
  obtain ⟨d,hd⟩ := Typical.here l m (show Valid k R from hr)
  refine ⟨d,fun S hs => ?_⟩
  choose a _ ha using fun i => exists_mem_notMem_of_card_lt_card
    (show (R i ∪ S i).card < (univ : Finset (Fin (n i))).card by
      rw [card_univ,Fintype.card_fin]; have := m.space i
      exact (card_union_le ..).trans_lt (by rw [hr,hs]; omega))
  have hx (i) : a i ∉ R i ∧ a i ∉ S i := by simpa using ha i
  have r : Ctx (fun i => k i+1) a a R :=
    fun i => ⟨by rw [hr],(hx i).1,(hx i).1⟩
  have s : Ctx (fun i => k i+1) a a S :=
    fun i => ⟨by rw [hs],(hx i).2,(hx i).2⟩
  apply path (P := fun X => Typical c X d) m.more r hd _ s
  intro X Y x y e hv
  obtain ⟨i,j,w⟩ := e.moves
  obtain ⟨z,he⟩ := Typical.here l m (show Valid k Y from fun i => Nat.succ.inj (y i).size)
  have hh : d = z := by
    by_contra h
    exact hf i j (Typical.adjacent l m (fun q => Nat.succ.inj (x q).size) hv he w h)
  exact hh ▸ he

end FracDenom.Windows
