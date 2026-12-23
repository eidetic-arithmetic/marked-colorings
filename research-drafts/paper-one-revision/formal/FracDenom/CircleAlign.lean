/-
The exterior of every first reading is the same set. In the narrow
case this is the point of the extra tree edges. It follows that the
whole matrix of intersections is recovered simultaneously.
-/
import FracDenom.CircleLift

open Finset SimpleGraph
namespace FracDenom.Rings
variable {V Ω : Type} {F : SimpleGraph V} {p k t : ℕ} [NeZero p]
    [Fintype Ω] [DecidableEq Ω] (h : Ratio p k)
    {f g : Fold (circle p k) Ω (k*t)} {c d : Ω → ZMod p}

omit [Fintype Ω] [DecidableEq Ω] in
lemma Agree.symm (a : Agree f g) : Agree g f := fun _ hi => (a _ hi).symm

omit [Fintype Ω] [DecidableEq Ω] in
lemma Agree.trans {j : Fold (circle p k) Ω (k*t)} (a : Agree f g) (b : Agree g j) :
    Agree f j := fun _ hi => (a _ hi).trans (b _ hi)

include h

theorem exterior (hn : Fintype.card Ω = p*t) (hf : Decodes f c)
    (hg : Decodes g d) (he : Agree f g)
    (hd : Disjoint (g.colors (left p k)) (f.colors 2)) :
    f.colors (left p k) \ pool c = g.colors (left p k) \ pool d := by
  have hh (u : Fold (circle p k) Ω (k*t)) (v : Ω → ZMod p) (a : Decodes u v) :
      (u.colors (left p k) \ pool v).card = k*t-t := by
    rw [card_sdiff,u.size,inter_comm,a.read,pool,intersection,left_inside h,a.size]
  refine eq_of_subset_of_card_le ?_ (by rw [hh _ _ hf,hh _ _ hg])
  intro o ho
  refine mem_sdiff.mpr ⟨?_,by rw [← pool_same h hf hg he]; exact (mem_sdiff.mp ho).2⟩
  rcases (show 2*k+1 ≤ p from h.room).eq_or_lt with e|e
  · exact narrow h e.symm hn hf hg he hd ho
  · exact wide h e hf hg he ho

variable (a : Fold (graph p k F) Ω (k*t)) (hn : Fintype.card Ω = p*t)
    (hc : F.Connected)
include hn

theorem active_parts (v : V) (c : Ω → ZMod p) (ha : Decodes (cut a v 0) c) :
    a.colors (X p k v) ∩ pool c = read a v ∧ a.colors (Y p v) ∩ pool c = read a v := by
  obtain ⟨d,hb⟩ := decode h (cut a v 1) hn
  have hi : read a v ⊆ pool c := signal_inside h hn ha hb (agree h a hn v)
    (a.separate (Link.extra v).adj)
  have hs := check_size h a hn v
  constructor
  · symm
    refine eq_of_subset_of_card_le (subset_inter inter_subset_left hi) ?_
    change ((cut a v 0).colors (left p k) ∩ pool c).card ≤ _
    rw [hs,ha.read,pool,intersection,left_inside h,ha.size]
  · symm
    refine eq_of_subset_of_card_le (subset_inter inter_subset_right hi) ?_
    change ((cut a v 1).colors 2 ∩ pool c).card ≤ _
    rw [hs,pool_same h ha hb (agree h a hn v),hb.read,pool,intersection,right_inside h,hb.size]

include hc

/-- All first readings have the same exterior. -/
theorem common_left (v w : V) :
    a.colors (X p k v) \ read a v = a.colors (X p k w) \ read a w := by
  choose c hd using fun (u : V) (i : Fin 3) => decode h (cut a u i) hn
  let E (u : V) := (cut a u 1).colors (left p k) \ pool (c u 1)
  have eq (u : V) (e : F.Adj u (parent F u)) : E u = E (parent F u) := by
    have he := ((agree h a hn (parent F u)).symm.trans
      (common h a hn e.symm.reachable)).trans (agree h a hn u)
    exact (exterior h hn (hd _ _) (hd _ _) he (a.separate (Link.guide u e).adj)).symm
  have he (u : V) : a.colors (X p k u) \ read a u = E u := by
    rw [← (active_parts h a hn u _ (hd u 0)).1,
      show ∀ S T : Finset Ω, S \ (S ∩ T) = S \ T from fun S T => by ext; simp]
    exact exterior h hn (hd u 0) (hd u 1) (agree h a hn u) (a.separate (Link.extra u).adj)
  rw [he,he,parent_const hc E eq v w]

theorem aligned (v w : V) :
    a.colors (X p k v) ∩ a.colors (Y p w) = read a v ∩ read a w := by
  apply Subset.antisymm _ (inter_subset_inter inter_subset_left inter_subset_right)
  intro o ho
  obtain ⟨hx,hy⟩ := mem_inter.mp ho
  have hv : o ∈ read a v := by
    by_contra h'
    have hl : o ∈ a.colors (X p k w) \ read a w :=
      common_left h a hn hc v w ▸ mem_sdiff.mpr ⟨hx,h'⟩
    exact (mem_sdiff.mp hl).2 (mem_inter.mpr ⟨(mem_sdiff.mp hl).1,hy⟩)
  obtain ⟨c,hc'⟩ := decode h (cut a v 0) hn
  obtain ⟨d,hd⟩ := decode h (cut a w 0) hn
  apply mem_inter.mpr
  refine ⟨hv,?_⟩
  change o ∈ read a w
  rw [← (active_parts h a hn w _ hd).2,
    ← pool_same h hc' hd (common h a hn (hc v w))]
  rw [← (active_parts h a hn v _ hc').1] at hv
  exact mem_inter.mpr ⟨hy,(mem_inter.mp hv).2⟩

theorem matched_restrict :
    ∃ (P : Finset Ω) (f : Fold F P t), P.card = 3*t ∧
      Matches f a (Function.Embedding.subtype _) := by
  obtain ⟨P,f,hP,hf⟩ := restrict h a hn hc
  exact ⟨P,f,hP,fun v w => by rw [aligned h a hn hc,map_inter,hf,hf]⟩

end FracDenom.Rings
