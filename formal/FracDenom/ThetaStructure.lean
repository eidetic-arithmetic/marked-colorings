/-
Order, degree and connectivity of the replacement.
-/
import FracDenom.ThetaGraph

open Finset SimpleGraph
namespace FracDenom.Theta

variable {V : Type} {G : SimpleGraph V} {t : Slots V}

theorem order (V : Type) [Fintype V] : Fintype.card (Site V) = 12*Fintype.card V := by
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm]

def near (i : Pin) := univ.filter (block.Adj i)

theorem nbound : ∀ i, (near i).card ≤ 3 := by decide
theorem nbound_port : ∀ p, (near (pin p)).card ≤ 2 := by decide

theorem degree [Finite V] (h : Assigned G t) : DegLE (net G t) 3 := by
  classical
  let := Fintype.ofFinite V
  rintro ⟨v,i⟩
  rw [← Girth.card_nbr]
  let B := (near i).image (Prod.mk v)
  have hb : B.card ≤ (near i).card := card_image_le
  have hint {y : Site V} (he : v = y.1) (ha : block.Adj i y.2) : y ∈ B :=
    mem_image.mpr ⟨y.2,mem_filter.mpr ⟨mem_univ _,ha⟩,by rw [he]⟩
  by_cases ex : ∃ u, G.Adj v u ∧ i = pin (t v u)
  · obtain ⟨u,hu,rfl⟩ := ex
    have hs : Girth.nbr (net G t) (v,pin (t v u)) ⊆ insert (point t u v) B := by
      intro y hy
      rcases Girth.mem_nbr.mp hy with ⟨he,ha⟩|⟨e,a,b⟩
      · exact mem_insert_of_mem (hint he ha)
      · have he := h v u y.1 hu e (pin_inj a)
        apply mem_insert.mpr
        left
        exact Prod.ext he.symm (by simpa [point,he] using b)
    exact (card_le_card hs).trans ((card_insert_le ..).trans
      (Nat.succ_le_succ (hb.trans (nbound_port _))))
  · have hs : Girth.nbr (net G t) (v,i) ⊆ B := by
      intro y hy
      rcases Girth.mem_nbr.mp hy with ⟨he,ha⟩|⟨e,a,b⟩
      · exact hint he ha
      · exact (ex ⟨_,e,a⟩).elim
    exact (card_le_card hs).trans (hb.trans (nbound _))

theorem to_hub (i : Pin) : block.Reachable 4 i := by
  have a := (show block.Adj 4 0 by decide).reachable
  have b := a.trans (show block.Adj 0 6 by decide).reachable
  have c := b.trans (show block.Adj 6 1 by decide).reachable
  have d := c.trans (show block.Adj 1 5 by decide).reachable
  have e := (show block.Adj 4 3 by decide).reachable
  have f := e.trans (show block.Adj 3 7 by decide).reachable
  have g := f.trans (show block.Adj 7 2 by decide).reachable
  have k := (show block.Adj 4 8 by decide).reachable
  have l := k.trans (show block.Adj 8 9 by decide).reachable
  have m := l.trans (show block.Adj 9 10 by decide).reachable
  have n := m.trans (show block.Adj 10 11 by decide).reachable
  fin_cases i <;> first | exact .rfl | assumption

theorem inside (G : SimpleGraph V) (t : Slots V) (v : V) (i j : Pin) :
    (net G t).Reachable (v,i) (v,j) :=
  Reachable.map (copy G t v) ((to_hub i).symm.trans (to_hub j))

theorem connected (hc : G.Connected) (t : Slots V) : (net G t).Connected := by
  obtain ⟨v⟩ := hc.nonempty
  refine @Connected.mk _ _ ?_ ⟨(v,4)⟩
  rintro ⟨a,i⟩ ⟨b,j⟩
  obtain ⟨w⟩ := hc.preconnected a b
  induction w generalizing i with
  | nil => exact inside ..
  | @cons a c b e _ ih =>
    exact (inside _ _ a i (pin (t a c))).trans ((point_iff.mpr e).reachable.trans
      (ih (pin (t c a))))

end FracDenom.Theta
