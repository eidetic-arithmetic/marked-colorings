/-
Changing the value at one letter would make it common to a residual family.
-/
import FracDenom.FourPairsOpposite

open Finset
namespace FracDenom.FourPairs

open Triples OpenPaths TripleLoad
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}
variable {C D : Finset I} {o r : I} {w : V}


theorem Hub.no_switch (p : Hub W M F d i x S T) (k : z ∈ S)
    (h : j ∈ M.erase i) (l : o ∈ M.erase i) (n : j ≠ o)
    (g : insert x (S.erase z) ∈ F o)
    (d' : ∀ w ∈ S, w ≠ z → insert x (S.erase w) ∈ F j) : False := by
  obtain ⟨e,b,t⟩ := (p.full j (mem_erase.mp h).2).off z
  have a := (p.full j (mem_erase.mp h).2).meet b
  have m : S.erase z ⊆ e := by
    intro y hy
    obtain ⟨r,v⟩ := mem_erase.mp hy
    obtain ⟨w,f,u,_,q⟩ := flip (size p.other) k v r.symm
    by_contra s
    have su : insert x T ⊆ e := by
      intro c hc
      have i' := p.fill f hc h (d' w f u)
      rw [q] at i'
      obtain ⟨z',l',v'⟩ := a i'
      simp only [mem_insert,mem_singleton] at v'
      rcases v' with rfl|rfl|rfl
      · exact l'
      · exact (t l').elim
      exact (s l').elim
    have y' := card_le_card su
    rw [size ((p.full j (mem_erase.mp h).2).sub b),card_insert_of_notMem p.root.off,
      size p.root.base] at y'
    omega
  have y := size ((p.full j (mem_erase.mp h).2).sub b)
  have r : (T ∩ e).card ≤ 1 := by
    have f := card_le_card (union_subset m (show T ∩ e ⊆ e from inter_subset_right))
    have b' := Disjoint.mono (erase_subset z S) (show T ∩ e ⊆ T from inter_subset_left) p.sep
    rw [card_union_of_disjoint b',size (drop (size p.other) k)] at f
    omega
  have v := card_sdiff_add_card_inter T e
  rw [size p.root.base] at v
  obtain ⟨f,u,w⟩ := exists_subset_card_eq (show 2 ≤ (T \ e).card by omega)
  have t' : f ∈ pairs T := mem_powersetCard.mpr ⟨u.trans sdiff_subset,w⟩
  obtain ⟨y',r',j'⟩ := a (p.lock k t' l h n g)
  have := (mem_insert.mp j').resolve_left (by grind)
  exact (mem_sdiff.mp (u this)).2 r'

theorem Hub.constant (p : Hub W M F d i x S T) :
    ∃ j ∈ M.erase i, ∀ z ∈ S, insert x (S.erase z) ∈ F j := by
  obtain ⟨o,r⟩ := card_pos.mp (show 0 < M.card by rw [p.three]; decide)
  let : Nonempty I := ⟨o⟩
  choose! f h g using fun z k => p.base (z:=z) k
  obtain ⟨u,a,v,b,n,m⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=f)
    (show (M.erase i).card < S.card by rw [p.two,size p.other]; decide) h
  refine ⟨_,h u a,?_⟩
  intro z k
  by_cases y : f z = f u
  · rw [← y]; exact g z k
  exfalso
  refine p.no_switch k (h u a) (h z k) (Ne.symm y) (g z k) ?_
  intro w l r
  have U : z ≠ u := fun eq => y (congrArg f eq)
  have V' : z ≠ v := fun eq => y ((congrArg f eq).trans m.symm)
  have e := one_of_three (size p.other) a b k n U.symm V'.symm
  have q : w ∈ ({u,v,z} : Finset _) := e ▸ l
  simp only [mem_insert,mem_singleton] at q
  rcases q with rfl|rfl|rfl
  · exact g w l
  · rw [m]; exact g w l
  exact (r rfl).elim

theorem Hub.both (p : Hub W M F d i x S T) : TwoSides W M F := by
  obtain ⟨j,h,g⟩ := p.constant
  obtain ⟨o,l,n⟩ := exists_mem_ne (by rw [p.two]; decide : 1 < (M.erase i).card) j
  refine ⟨S,p.other,T,p.root.base,p.sep,j,(mem_erase.mp h).2,o,
    (mem_erase.mp l).2,n.symm,?_,?_⟩
  · intro e k z a r m b
    obtain ⟨y,u,_,t⟩ := absent (size p.other) k
    rw [← t] at b
    exact p.opposite u a h (g _ u) m b
  intro e k z a r m b
  have s : r ∈ M.erase i := by
    refine mem_erase.mpr ⟨?_,m⟩
    rintro rfl
    rcases p.root.rule b with t|⟨t,_⟩
    · exact disjoint_left.mp p.sep a (t ▸ mem_insert_self ..)
    exact (show x ∉ insert z e by
      simp [show x ≠ z from fun w => p.out (w.symm ▸ a),
        show x ∉ e from fun v => p.root.off (down k v)]) t
  refine two_same p.two s l h ?_ n
  rintro rfl
  exact ((p.full _ m).meet b (g z a)).not_disjoint (p.cross a k)

theorem ordinary (p : Plain W M F d) : TwoSides W M F := by
  obtain ⟨i,h,t⟩ := p.high
  rcases t.form with ⟨x,T,g⟩|⟨T,g⟩
  · obtain ⟨_,q⟩ := plain_hub p h g
    exact q.both
  exact ordinary_majority p h g

end FracDenom.FourPairs
