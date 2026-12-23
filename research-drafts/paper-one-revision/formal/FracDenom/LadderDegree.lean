/-
There are at most three neighbors in a ladder, and at most two
at a corner or at an interior point of a rung.
-/
import FracDenom.LadderDetour

open Finset SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned Port)

variable {D : ℕ} {V : Type} {G : SimpleGraph V} {t : Slots V}
    {x y z : Pin D}

noncomputable abbrev near (x : Pin D) := Girth.nbr (block D) x

def endPin (x : Pin D) := x.col = 0 ∨ x.col = span D x.row
def boundary (x : Pin D) := x.row = 0 ∨ x.row = 6*D

theorem rung_unique (hx : endPin x) (h : x.row = y.row ∧ Consec x.col y.col)
    (g : x.row = z.row ∧ Consec x.col z.col) : y = z := by
  obtain ⟨ha,hb⟩ := h
  obtain ⟨hc,he⟩ := g
  have hy := y.hc
  have hz := z.hc
  rw [← ha] at hy
  rw [← hc] at hz
  unfold endPin at hx
  unfold Consec at hb he
  exact Pin.ext (by omega) (by omega)

theorem rail_unique (hd : 0 < D) (h : (rails D).Adj x y) (g : (rails D).Adj x z)
    (hr : y.row = z.row) : y = z :=
  side_ext y z (end_of h.symm) (end_of g.symm) hr ((side_tag hd h).symm.trans (side_tag hd g))

theorem ends_size (hd : 0 < D) (hx : endPin x) :
    (near x).card ≤ 3 ∧ (boundary x → (near x).card ≤ 2) := by
  let L (y : Pin D) := if x.row = y.row then 0 else if x.row < y.row then 1 else (2 : ℕ)
  have inj : Set.InjOn L (near x) := by
    intro y hy z hz he
    unfold L at he
    have ha := Girth.mem_nbr.mp hy
    have hb := Girth.mem_nbr.mp hz
    rcases ha with a|a <;> rcases hb with b|b
    · exact rung_unique hx a b
    · have h := a.1
      have u : Consec x.row z.row := b.1
      unfold Consec at u
      split_ifs at he; omega
    · have h := b.1
      have u : Consec x.row y.row := a.1
      unfold Consec at u
      split_ifs at he; omega
    · apply rail_unique hd a b
      have u : Consec x.row y.row := a.1
      have v : Consec x.row z.row := b.1
      unfold Consec at u v
      split_ifs at he <;> omega
  constructor
  · refine (card_le_card_of_injOn L ?_ inj).trans_eq (card_range 3)
    intro y _
    rw [mem_coe,mem_range]
    unfold L
    split_ifs <;> omega
  intro he
  let T : Finset ℕ := {0,if x.row = 0 then 1 else 2}
  refine (card_le_card_of_injOn (t := T) L ?_ inj).trans ((card_insert_le ..).trans (by simp))
  intro y _
  change L y ∈ T
  rw [show T = insert 0 {if x.row = 0 then 1 else 2} from rfl,mem_insert,mem_singleton]
  have := y.hr
  unfold L
  unfold boundary at he
  split_ifs <;> omega

theorem middle_size (hx : ¬ endPin x) : (near x).card ≤ 2 := by
  have one (y) (hy : y ∈ near x) : x.row = y.row ∧ Consec x.col y.col :=
    (show _ ∨ _ from Girth.mem_nbr.mp hy).resolve_right fun h => hx (end_of h)
  let T : Finset ℕ := {x.col-1,x.col+1}
  suffices h : (near x).card ≤ T.card from h.trans ((card_insert_le ..).trans (by simp))
  apply card_le_card_of_injOn Pin.col
  · intro y hy
    obtain ⟨_,h⟩ := one y hy
    unfold Consec at h
    simp [T]; omega
  · intro y hy z hz he
    exact Pin.ext ((one y hy).1.symm.trans (one z hz).1) he

theorem nbound (hd : 0 < D) (x : Pin D) : (near x).card ≤ 3 := by
  by_cases hx : endPin x
  · exact (ends_size hd hx).1
  · exact (middle_size hx).trans (by decide)

theorem is_corner (D : ℕ) (p : Port) : endPin (corner D p) ∧ boundary (corner D p) := by
  fin_cases p <;> simp [endPin,boundary,corner,left_col,right_col (Nat.zero_le _),right_col le_rfl,
    left_row (Nat.zero_le _),left_row le_rfl,right_row (Nat.zero_le _),right_row le_rfl]

theorem nbound_port (hd : 0 < D) (p : Port) : (near (corner D p)).card ≤ 2 :=
  (ends_size hd (is_corner D p).1).2 (is_corner D p).2

theorem degree [Finite V] (hd : 0 < D) (h : Assigned G t) : DegLE (net D G t) 3 := by
  classical
  let := Fintype.ofFinite V
  rintro ⟨v,i⟩
  rw [← Girth.card_nbr]
  let B := (near i).image (Prod.mk v)
  have hb : B.card ≤ (near i).card := card_image_le
  have hint {y : Site D V} (he : v = y.1) (ha : (block D).Adj i y.2) : y ∈ B :=
    mem_image.mpr ⟨y.2,Girth.mem_nbr.mpr ha,by rw [he]⟩
  by_cases ex : ∃ u, G.Adj v u ∧ i = corner D (t v u)
  · obtain ⟨u,hu,rfl⟩ := ex
    have hs : Girth.nbr (net D G t) (v,corner D (t v u)) ⊆ insert (point D t u v) B := by
      intro y hy
      rcases Girth.mem_nbr.mp hy with ⟨he,ha⟩|⟨e,a,b⟩
      · exact mem_insert_of_mem (hint he ha)
      · have he := h v u y.1 hu e (corner_inj hd a)
        apply mem_insert.mpr
        left
        exact Prod.ext he.symm (by simpa [point,he] using b)
    exact (card_le_card hs).trans ((card_insert_le ..).trans
      (Nat.succ_le_succ (hb.trans (nbound_port hd _))))
  · have hs : Girth.nbr (net D G t) (v,i) ⊆ B := by
      intro y hy
      rcases Girth.mem_nbr.mp hy with ⟨he,ha⟩|⟨e,a,b⟩
      · exact hint he ha
      · exact (ex ⟨_,e,a⟩).elim
    exact (card_le_card hs).trans (hb.trans (nbound hd _))

end FracDenom.Ladder
