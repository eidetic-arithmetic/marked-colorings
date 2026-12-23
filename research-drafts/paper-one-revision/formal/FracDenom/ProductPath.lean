/-
Connect any two tuples by single exchanges. The path can be
chosen to preserve all memberships on which the endpoints agree.
-/
import FracDenom.ProductSpace

open Finset SimpleGraph
namespace FracDenom.Palettes

variable {Ω : Type} [DecidableEq Ω] {A B C : Finset Ω} {x y : Ω}

theorem difference (ha : A.card = B.card) (h : A ≠ B) :
    ∃ x, x ∈ A ∧ x ∉ B := by
  by_contra! hn
  exact h (eq_of_subset_of_card_le (fun _ e => hn _ e) ha.ge)

theorem closer (ha : A.card = B.card) (h : A ≠ B) :
    ∃ x y C, Change x y A C ∧ C.card = A.card ∧ (C \ B).card < (A \ B).card ∧
      A ∩ B ⊆ C ∧ C ⊆ A ∪ B := by
  obtain ⟨x,hx,hx'⟩ := difference ha h
  obtain ⟨y,hy,hy'⟩ := difference ha.symm (Ne.symm h)
  obtain ⟨C,e,hc⟩ := change hx hy'
  refine ⟨x,y,C,e,hc,card_lt_card ?_,?_,?_⟩
  · apply Finset.ssubset_iff.mpr
    refine ⟨x,by simp [e.lost],?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact mem_sdiff.mpr ⟨hx,hx'⟩
    rcases mem_sdiff.mp h with ⟨hz,hz'⟩
    exact mem_sdiff.mpr ⟨((e.entry _).mp hz).resolve_left
      (fun he => hz' (he.symm ▸ hy)) |>.2,hz'⟩
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_inter.mp hz
    exact (e.entry _).mpr (Or.inr ⟨fun he => hx' (he ▸ hv),hu⟩)
  · intro z hz
    rcases (e.entry _).mp hz with rfl|⟨_,hz⟩
    · exact mem_union_right _ hy
    exact mem_union_left _ hz

variable {p k : ℕ} {I : Type} {P : I → Layer p k} {i : I}
    {a b : Letter (P i)} {u v w : Point P}

structure Move (i : I) (a b : Letter (P i)) (u v : Point P) : Prop where
  here : Change a b (u i).val (v i).val
  away : ∀ j, j ≠ i → u j = v j

theorem Move.flip (h : Move i a b u v) : Move i b a v u :=
  ⟨h.here.flip,fun j he => (h.away j he).symm⟩

theorem Move.exists (hx : a ∈ (v i).val) (hy : b ∉ (v i).val) :
    ∃ u, Move i a b v u := by
  classical
  obtain ⟨C,e,hc⟩ := change hx hy
  refine ⟨Function.update v i ⟨C,hc.trans (v i).property⟩,?_,?_⟩
  · rw [Function.update_self]; exact e
  · intro j hj; rw [Function.update_of_ne hj]

theorem Move.near (h : Move i a b u v) (j : I) :
    ((u j).val ∪ (v j).val).card ≤ (P j).s+1 := by
  by_cases hj : j = i
  · subst j
    exact h.here.close.union (v i).property
  rw [h.away _ hj,union_idempotent,(v j).property]
  omega

def Within (u w v : Point P) :=
  ∀ j, (u j).val ∩ (w j).val ⊆ (v j).val ∧ (v j).val ⊆ (u j).val ∪ (w j).val

theorem Within.here (u w : Point P) : Within u w u :=
  fun _ => ⟨inter_subset_left,subset_union_left⟩

variable [Fintype I]

def distance (u w : Point P) := ∑ j, ((u j).val \ (w j).val).card

theorem next (e : Within u w v) (hn : v ≠ w) :
    ∃ v', Within u w v' ∧ distance v' w < distance v w ∧
      ∃ i a b, Move i a b v v' := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨a,b,C,he,hc,hd,hl,hu⟩ :=
    closer ((v i).property.trans (w i).property.symm) (fun h => hi (Subtype.ext h))
  let v' := Function.update v i (⟨C,hc.trans (v i).property⟩ : State (P i))
  have hv : (v' i).val = C := by simp [v']
  have ha (j) (hj : j ≠ i) : v' j = v j := Function.update_of_ne hj ..
  refine ⟨v',?_,?_,i,a,b,by rw [hv]; exact he,fun j hj => (ha j hj).symm⟩
  · intro j
    by_cases hj : j = i
    · subst j; rw [hv]
      exact ⟨(subset_inter (e i).1 inter_subset_right).trans hl,
        hu.trans (union_subset (e i).2 subset_union_right)⟩
    rw [ha _ hj]; exact e _
  · apply sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j; rw [hv]; exact hd.le
      rw [ha _ hj]
    · exact ⟨i,mem_univ _,by rw [hv]; exact hd⟩

theorem path {D : Point P → Prop} (du : D u) (w : Point P)
    (step : ∀ {v z : Point P} {i : I} {a b : Letter (P i)}, Within u w v →
      Within u w z → Move i a b v z → D v → D z) : D w := by
  suffices ∀ n, ∀ v, distance v w ≤ n → Within u w v → D v → D w from
    this _ u le_rfl (Within.here u w) du
  intro n
  induction n with
  | zero =>
    intro v hd e h
    by_cases he : v = w
    · exact he ▸ h
    obtain ⟨_,_,hh,_⟩ := next e he
    omega
  | succ n ih =>
    intro v hd e h
    by_cases he : v = w
    · exact he ▸ h
    obtain ⟨z,hz,hh,i,a,b,hm⟩ := next e he
    exact ih z (by omega) hz (step e hz hm h)

end FracDenom.Palettes
