/-
The three shared lists fix a common palette for the larger groups.
-/
import FracDenom.DoublingCross

open Finset
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t : ℕ} {Ω : Type} [Fintype Ω]
variable {Z e f : Finset (Fin (2*c))} {a b i : Fin (2*c)} {o : Ω}
variable {l : Ω → Option (Fin (2*c) ⊕ Fin c)}
variable {F H : Finset (Fin (2*c)) → Finset Ω}

theorem through (h : Z.card = 3) (p : a ∈ Z) : ∃ e ∈ pairs Z, a ∈ e := by
  obtain ⟨b,u,n⟩ := exists_mem_ne (show 1 < Z.card by omega) a
  exact ⟨{a,b},mem_powersetCard.mpr ⟨by simp [insert_subset_iff,p,u],card_pair n.symm⟩,by simp⟩

theorem away (h : Z.card = 3) (a : Letters c) : ∃ e ∈ pairs Z, a ∉ e := by
  have u : 2 ≤ (Z.erase a).card := by
    by_cases g : a ∈ Z
    · rw [card_erase_of_mem g,h]
    rw [erase_eq_of_notMem g,h]; omega
  obtain ⟨e,h,d⟩ := exists_subset_card_eq u
  exact ⟨e,mem_powersetCard.mpr ⟨h.trans (erase_subset ..),d⟩,fun i => notMem_erase a Z (h i)⟩

noncomputable def pool (Z : Finset (Letters c)) (F : Finset (Letters c) → Finset Ω) :=
  univ \ (pairs Z).biUnion F

theorem Rule.united (q : Rule k Z l) (p : Coloring k F) (g : Follows Z l F) :
    (pairs Z).biUnion F = tags l none ∪ Z.biUnion (fun x => tags l (some (.inl x))) := by
  ext o
  rw [mem_union,mem_biUnion,mem_tags,mem_biUnion]
  constructor
  · rintro ⟨e,he,i⟩
    obtain ⟨h,d⟩ := mem_powersetCard.mp he
    rcases g d i with ⟨x,u,v⟩|⟨j,-⟩
    · exact .inr ⟨x,h u,mem_tags.mpr v⟩
    exact .inl j
  rintro (j|⟨x,u,v⟩)
  · obtain ⟨x,s⟩ := card_pos.mp (show 0 < Z.card by rw [q.three]; decide)
    obtain ⟨e,he,_⟩ := through q.three s
    exact ⟨e,he,q.shared p g j he⟩
  obtain ⟨e,h,w⟩ := through q.three u
  refine ⟨e,h,(q.forced p g (mem_powersetCard.mp h).2 (inside h)).mpr ?_⟩
  exact .inl ⟨x,w,mem_tags.mp v⟩

theorem Rule.pool_size (q : Rule k Z l) (p : Coloring k F) (g : Follows Z l F)
    (n : Fintype.card Ω + 2 = 2*c*(k+1)) : (pool Z F).card = (2*c-3)*(k+1) := by
  let A := fun x : Letters c => tags l (some (.inl x))
  have d : (Z : Set (Letters c)).PairwiseDisjoint A :=
    fun _ _ _ _ v => separate (by simp [v])
  have j : Disjoint (tags l none) (Z.biUnion A) :=
    disjoint_left.mpr fun o u w => by
      obtain ⟨x,_,r⟩ := mem_biUnion.mp w
      exact disjoint_left.mp (separate (l:=l) (y:=some (.inl x)) (by simp)) u r
  have u : (Z.biUnion A).card = 3*k := by
    rw [card_biUnion d,sum_congr rfl (g:=fun _ => k) (fun x hx => q.low x hx),
      sum_const,q.three,smul_eq_mul]
  rw [pool,card_sdiff_of_subset (subset_univ _),card_univ,q.united p g,
    card_union_of_disjoint j,q.single,u,Nat.sub_mul]
  omega

theorem in_pool (g : Follows Z l F) (w : i ∉ Z) :
    tags l (some (.inl i)) ⊆ pool Z F := by
  intro o h
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  obtain h' := mem_tags.mp h
  intro b
  obtain ⟨e,u,v⟩ := mem_biUnion.mp b
  obtain ⟨a,d⟩ := mem_powersetCard.mp u
  rcases g d v with ⟨x,hx,y⟩|⟨y,_⟩
  · rw [h'] at y
    have : i = x := by simpa using y
    exact w (this.symm ▸ a hx)
  simp [h'] at y

end FracDenom.Doubling
