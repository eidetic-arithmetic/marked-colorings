/-
An independent leaf triple gives three distinct open paths at its center.
-/
import FracDenom.OpenPathsChoice

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}


noncomputable def charge (W : Finset V) (G A H : Finset (Finset V)) :=
  (opened W G).filter (fun e => inside G e ⊆ H ∧ H.card = 3 ∧ (leftOver G A).Nonempty)

theorem insert_inj (h : ∀ e ∈ P, x ∉ e) : Set.InjOn (insert x) (P : Set (Finset V)) := by
  intro e i f j d
  simpa only [erase_insert (h _ i),erase_insert (h _ j)] using congrArg (·.erase x) d

theorem star_charge (h : G ⊆ pairs W) (t : Root W A x T) (l : rays x T ⊆ G)
    (p : (leftOver G A).Nonempty) : 3 ≤ (charge W G A (rays x T)).card := by
  have n : ∀ e ∈ pairs T, x ∉ e := fun _ k u => t.off (down k u)
  have d : Avoid G T := by
    obtain ⟨e,i⟩ := p
    have r := mem_singleton.mp (unused_root t l i)
    subst e
    exact (mem_filter.mp i).2
  have s : (pairs T).image (insert x) ⊆ charge W G A (rays x T) := by
    intro e i
    obtain ⟨f,k,rfl⟩ := mem_image.mp i
    have a := even_inside h d k l
    have g : f ∈ pairs W := mem_powersetCard.mpr ⟨(down k).trans (down t.base),size k⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨tri_add g t.center (n _ k),?_⟩,?_,?_,p⟩
    · rw [a,rays_card,size k]
    · rw [a]; exact image_mono (fun y => ({x,y} : Finset V)) (down k)
    rw [rays_card,size t.base]
  have r := card_le_card s
  rwa [card_image_of_injOn (insert_inj n),card_three (size t.base)] at r

theorem Choice.pay (c : Choice W A K) (h : G ⊆ pairs W)
    (s : K ⊆ G) (u : H ⊆ K) :
    3*(leftOver G A).card + 10*H.card ≤ 30 + (charge W G A H).card := by
  have a := card_le_card (leftOver_anti s A)
  have b := card_le_card u
  have g := c.cap
  rcases c with w|⟨T,t,rfl⟩|⟨x,T,t,rfl⟩
  · have := w.2.2; omega
  · rw [unused_majority t s,card_empty]; omega
  have j := card_le_card (unused_root t s)
  rw [card_singleton] at j
  by_cases r : (leftOver G A).Nonempty
  · by_cases k : 3 ≤ H.card
    · have z := eq_of_subset_of_card_le u (g.trans k)
      subst H
      have := star_charge h t s r
      omega
    omega
  rw [not_nonempty_iff_eq_empty.mp r,card_empty]
  omega

theorem Choice.owner (c : Choice W A K) (s : K ⊆ G) (u : H ⊆ K)
    (j : e ∈ charge W G A H) : ∃ x T, Root W A x T ∧ H = rays x T ∧ Avoid G T := by
  obtain ⟨_,_,d,p⟩ := mem_filter.mp j
  have k := eq_of_subset_of_card_le u (c.cap.trans d.ge)
  subst H
  rcases c with w|⟨T,t,rfl⟩|⟨x,T,t,rfl⟩
  · have := w.1; omega
  · rw [unused_majority t s] at p; simp at p
  obtain ⟨f,q⟩ := p
  have r := mem_singleton.mp (unused_root t s q)
  subst f
  exact ⟨x,T,t,rfl,(mem_filter.mp q).2⟩

theorem charge_sep (q : Disjoint H L) :
    Disjoint (charge W G A H) (charge W G B L) := by
  refine disjoint_left.mpr fun e h j => ?_
  obtain ⟨v,s,_⟩ := mem_filter.mp h
  have d := (mem_filter.mp v).2
  obtain ⟨f,i⟩ := card_pos.mp (by omega : 0 < (inside G e).card)
  exact disjoint_left.mp q (s i) ((mem_filter.mp j).2.1 i)

end FracDenom.OpenPaths
