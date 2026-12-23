/-
When no pair persists, the typical value agrees across every
edge of the Johnson graph, hence over all sets of the given size.
-/
import FracDenom.FareyTypical

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

variable [Fintype V] {d e : W}

theorem Typical.adjacent (l : Rule k c) (m : Width k V) (h : R.card = k)
    (u : Typical c R d) (v : Typical c S e) (w : Change a b R S) (de : d ≠ e) :
    Persistent k c a b := by
  obtain ⟨U,r,rfl,rfl⟩ := source w h
  obtain ⟨x,y,f⟩ := u
  obtain ⟨z,t,g⟩ := v
  have hv := r.size
  have hk := m.depth
  obtain ⟨i,hi,hix,hiz⟩ := member (show 3 ≤ U.card by omega) x z
  obtain ⟨j,hj,hja,hjb,hjy,hjt⟩ := m.fresh (show U.card ≤ k+2 by omega) a b y t
  obtain ⟨j',hj',hja',hjb',hjy',hjt'⟩ := m.fresh
    (show (insert j U).card ≤ k+2 by have := card_insert_le j U; omega) a b y t
  obtain ⟨hjj,hj'⟩ : j' ≠ j ∧ j' ∉ U := by simpa using hj'
  obtain ⟨X,hX,_⟩ := change hi hj
  obtain ⟨Y,hY,_⟩ := change hi hj'
  apply l.persist m (r.step hX hja hjb) (r.step hY hja' hjb') ⟨_,_,fork hX hY hjj.symm⟩
  · exact fun he => de ((f (under hX r.left hja) hix hjy).symm.trans
      (he.trans (g (under hX r.right hjb) hiz hjt)))
  exact fun he => de ((f (under hY r.left hja') hix hjy').symm.trans
    (he.trans (g (under hY r.right hjb') hiz hjt')))

theorem uniform (l : Rule k c) (m : Width k V) (hf : ∀ a b, ¬Persistent k c a b) :
    ∃ d, ∀ X : Finset V, X.card = k → Typical c X d := by
  have hh := m.spare
  obtain ⟨R,_,hr⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset V).card by rw [card_univ]; omega)
  obtain ⟨d,hd⟩ := Typical.here l m hr
  refine ⟨d,fun S hs => ?_⟩
  have hu : (R ∪ S).card < (univ : Finset V).card := by
    rw [card_univ]; exact (card_union_le ..).trans_lt (by omega)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hx,hy⟩ : a ∉ R ∧ a ∉ S := by simpa using ha
  have r : Context (k+1) a a R := ⟨by rw [hr],hx,hx⟩
  have s : Context (k+1) a a S := ⟨by rw [hs],hy,hy⟩
  apply path (P := fun X => Typical c X d) r hd _ s
  rintro X Y x y ⟨i,j,w⟩ hv
  obtain ⟨e,he⟩ := Typical.here l m (show Y.card = k by have := y.size; omega)
  have hh : d = e := by
    by_contra h
    exact hf i j (Typical.adjacent l m (by have := x.size; omega) hv he w h)
  exact hh ▸ he

end FracDenom.Farey
