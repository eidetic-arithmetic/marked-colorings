/-
Exchange one batch at a time between the two extra sets of a
ladder. Only a single spare batch is required in the palette.
-/
import FracDenom.ThetaLift

open Finset
namespace FracDenom.Ladder

variable {Ω : Type} {S : Finset Ω} {a d : ℕ}

structure State (S : Finset Ω) (a : ℕ) where
  x : Finset Ω
  y : Finset Ω
  cx : x.card = a
  cy : y.card = a
  dx : Disjoint x S
  dy : Disjoint y S
  sep : Disjoint x y

def State.flip (p : State S a) : State S a :=
  ⟨p.y,p.x,p.cy,p.cx,p.dy,p.dx,p.sep.symm⟩

variable [DecidableEq Ω]

structure Step (d : ℕ) (p q : State S a) : Prop where
  left : (p.x ∪ q.x).card ≤ a+d
  right : (p.y ∪ q.y).card ≤ a+d
  apart : Disjoint (p.x ∪ q.x) (p.y ∪ q.y)

variable {p q : State S a}

theorem Step.flip (h : Step d p q) : Step d p.flip q.flip :=
  ⟨h.right,h.left,h.apart.symm⟩

theorem Step.of_left (hx : p.x = q.x) (hy : (p.y ∪ q.y).card ≤ a+d) : Step d p q := by
  refine ⟨by rw [hx,union_idempotent,q.cx]; omega,hy,?_⟩
  rw [← hx,union_idempotent]
  exact disjoint_union_right.mpr ⟨p.sep,by rw [hx]; exact q.sep⟩

theorem Step.of_right (hy : p.y = q.y) (hx : (p.x ∪ q.x).card ≤ a+d) : Step d p q :=
  (Step.of_left (p := p.flip) (q := q.flip) hy hx).flip

theorem Step.refl (d : ℕ) (p : State S a) : Step d p p :=
  Step.of_left rfl (by rw [union_idempotent,p.cy]; omega)

variable [Fintype Ω]

/-- Clear a batch U from the right set without touching the left set. -/
theorem clear_batch (p : State S a) (U : Finset Ω) (hu : U.card ≤ d)
    (room : S.card+2*a+d ≤ Fintype.card Ω) :
    ∃ q : State S a, Step d p q ∧ p.x = q.x ∧ Disjoint U q.y := by
  let B := S ∪ p.x ∪ U
  have hs : p.y \ U ⊆ univ \ B := by
    intro z hz
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨mem_univ z,fun h => ?_⟩
    rcases mem_union.mp ((mem_union.mp h).resolve_right hn) with h|h
    · exact disjoint_left.mp p.dy hy h
    · exact disjoint_left.mp p.sep h hy
  have hc : a ≤ (univ \ B).card := by
    have he := card_sdiff_add_card_eq_card (subset_univ B)
    have hh := card_union_le (S ∪ p.x) U
    rw [card_univ] at he
    rw [card_union_of_disjoint p.dx.symm,p.cx] at hh
    unfold B at *
    omega
  obtain ⟨Y,hY,hb,hy⟩ := exists_subsuperset_card_eq hs (card_le_card sdiff_subset |>.trans_eq p.cy) hc
  have hd : Disjoint Y B := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hb hz)).2
  obtain ⟨ht,hu'⟩ := disjoint_union_right.mp hd
  obtain ⟨hs',hx⟩ := disjoint_union_right.mp ht
  let q : State S a := ⟨p.x,Y,p.cx,hy,p.dx,hs',hx.symm⟩
  refine ⟨q,Step.of_left rfl ?_,rfl,hu'.symm⟩
  have h : p.y ∪ Y ⊆ U ∪ Y := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · by_cases hu : z ∈ U
      · exact mem_union_left _ hu
      · exact mem_union_right _ (hY (mem_sdiff.mpr ⟨h,hu⟩))
    · exact mem_union_right _ h
  exact (card_le_card h).trans ((card_union_le U Y).trans (by omega))

omit [Fintype Ω] in
/-- Install a batch of the target, keeping all previous matches. -/
theorem install (p q : State S a) (U : Finset Ω) (hu : U ⊆ q.x \ p.x)
    (hc : U.card ≤ d) (hy : Disjoint U p.y) :
    ∃ r : State S a, Step d p r ∧ p.y = r.y ∧ (q.x \ r.x).card + U.card ≤ (q.x \ p.x).card := by
  have ht : U ⊆ q.x := hu.trans sdiff_subset
  have hd : Disjoint U p.x := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hu hz)).2
  have hj : (p.x ∩ q.x) ∪ U ⊆ q.x := union_subset inter_subset_right ht
  obtain ⟨X,hX,hb,hx⟩ := exists_subsuperset_card_eq
    (union_subset_union (inter_subset_left (s₁ := p.x) (s₂ := q.x)) (Subset.refl U))
    ((card_le_card hj).trans_eq q.cx) (p.cx.symm.le.trans (card_le_card subset_union_left))
  have hs : Disjoint X S := (disjoint_union_left.mpr ⟨p.dx,q.dx.mono_left ht⟩).mono_left hb
  have he : Disjoint X p.y := (disjoint_union_left.mpr ⟨p.sep,hy⟩).mono_left hb
  let r : State S a := ⟨X,p.y,hx,p.cy,hs,p.dy,he⟩
  refine ⟨r,Step.of_right rfl ?_,rfl,?_⟩
  · exact (card_le_card (union_subset subset_union_left hb)).trans
      ((card_union_le p.x U).trans (by rw [p.cx]; omega))
  · have h : (q.x \ X) ∪ U ⊆ q.x \ p.x := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · obtain ⟨hq,hn⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨hq,fun hp => hn (hX (mem_union_left _ (mem_inter.mpr ⟨hp,hq⟩)))⟩
      · exact hu h
    have hh : Disjoint (q.x \ X) U := disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h).2 (hX (mem_union_right _ h'))
    exact (card_union_of_disjoint hh).symm.le.trans (card_le_card h)

end FracDenom.Ladder
