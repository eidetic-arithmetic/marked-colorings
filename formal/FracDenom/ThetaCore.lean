/-
A smallest switch with a given positive upper bound on the rise
has no bridge before the switch. All cuts after it have size at
least three by the two-edge gluing law.
-/
import FracDenom.ThetaCut
import FracDenom.ThetaEnd
import FracDenom.AppendTriangle

open Finset SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed

variable {V : Type} {G H : SimpleGraph V} {a b : V} {r : ℝ}

/-- Every nontrivial cut has an edge other than the specified pair. -/
def NoBridge (G : SimpleGraph V) : Prop :=
  ∀ i j : V, ∀ P : V → Prop, (∀ x y, G.Adj x y → ¬ Ends x y i j → P x → P y) →
    ∀ x y, P x → P y

theorem NoBridge.mono (h : NoBridge G) (e : G ≤ H) : NoBridge H :=
  fun i j P hP => h i j P (fun x y he => hP x y (e he))

theorem part_plane (S : Finset V) (h : IsPlanar G) : IsPlanar (part G S) := by
  obtain ⟨f,hi,ht,he⟩ := h
  refine ⟨fun x => f x.val,fun x y h => Subtype.ext (hi h),?_,?_⟩
  · intro u v w e a b
    exact ht u v w e (fun h => a (Subtype.ext h)) (fun h => b (Subtype.ext h))
  · intro u v x y e d a b c g
    exact he u v x y e d (fun h => a (Subtype.ext h)) (fun h => b (Subtype.ext h))
      (fun h => c (Subtype.ext h)) (fun h => g (Subtype.ext h))

theorem part_join {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) :
    part (G ⊔ edge a b) S = part G S ⊔ edge ⟨a,ha⟩ ⟨b,hb⟩ := by
  ext x y
  change G.Adj x.val y.val ∨ (edge a b).Adj x.val y.val ↔
    G.Adj x.val y.val ∨ (edge (⟨a,ha⟩ : S) ⟨b,hb⟩).Adj x y
  simp only [edge_adj,ne_eq,Subtype.ext_iff]

variable [Fintype V]

theorem part_degree (S : Finset V) {D : ℕ} (h : DegLE G D) : DegLE (part G S) D := by
  intro x
  rw [← Girth.card_nbr]
  apply le_trans _ ((Girth.card_nbr G x.val).trans_le (h x.val))
  exact card_le_card_of_injOn Subtype.val (fun _ he => Girth.mem_nbr.mpr ((Girth.mem_nbr (G := part G S)).mp he))
    Subtype.val_injective.injOn

def Orders (r : ℝ) (n : ℕ) := ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (K : SimpleGraph W) (x y : W), Fintype.card W = n ∧ Input K x y r

variable [DecidableEq V] (h : Input G a b r)
include h

theorem Input.keep {S : Finset V} (hs : 3 < fracChromaticNumber (part (G ⊔ edge a b) S)) :
    Orders r S.card := by
  have hg : fracChromaticNumber (part G S) ≤ 3 :=
    (chi_hom (G := part G S) (H := G) ⟨Subtype.val,fun he => he⟩).trans h.before
  have hab : a ∈ S ∧ b ∈ S := by
    by_contra hn
    have hc : part (G ⊔ edge a b) S →g G := by
      refine ⟨Subtype.val,?_⟩
      intro x y e
      rcases (show (G ⊔ edge a b).Adj x.val y.val from e) with he|he
      · exact he
      · rcases ((edge_adj ..).mp he).1 with ⟨he,hf⟩|⟨he,hf⟩
        · exact (hn ⟨he ▸ x.2,hf ▸ y.2⟩).elim
        · exact (hn ⟨hf ▸ y.2,he ▸ x.2⟩).elim
    exact hs.not_ge ((chi_hom hc).trans h.before)
  have hu := (chi_hom (G := part (G ⊔ edge a b) S) (H := G ⊔ edge a b)
    ⟨Subtype.val,fun he => he⟩)
  refine ⟨S,inferInstance,inferInstance,part G S,⟨a,hab.1⟩,⟨b,hab.2⟩,Fintype.card_coe S,
    fun e => h.ne (congrArg Subtype.val e),h.missing,?_,?_,hg,?_,?_⟩ <;> rw [← part_join]
  · exact part_plane S h.plane
  · exact part_degree S h.degree
  · exact sub_pos.mpr hs
  · exact (sub_le_sub_right hu 3).trans h.small

theorem Input.no_bridge (least : ∀ n, Orders r n → Fintype.card V ≤ n) : NoBridge G := by
  classical
  intro i j P hP x y hx
  by_contra hy
  let S := univ.filter P
  have hx' : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hy' : y ∉ S := fun e => hy (mem_filter.mp e).2
  have low (T : Finset V) (z : V) (hz : z ∉ T) :
      fracChromaticNumber (part (G ⊔ edge a b) T) ≤ 3 := by
    by_contra! he
    have ht : T ⊂ univ := ⟨subset_univ _,fun h' => hz (h' (mem_univ z))⟩
    exact (card_lt_card ht).not_ge (by rw [card_univ]; exact least _ (h.keep he))
  have hsmall : fracChromaticNumber (G ⊔ edge a b) ≤ 3 := by
    apply two_cut a b i j ⟨x,hx'⟩ ⟨y,mem_compl.mpr hy'⟩ _
      (low S y hy') (low _ x (fun hh => (mem_compl.mp hh) hx'))
    intro u hu v hv e
    rcases e with e|e
    · exact Or.inr (by_contra fun hn => hv (mem_filter.mpr ⟨mem_univ _,
        hP u v e hn (mem_filter.mp hu).2⟩))
    · exact Or.inl ((edge_adj ..).mp e).1
  exact h.rises.not_ge (sub_nonpos.mpr hsmall)

theorem Input.core :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W) (x y : W),
      Fintype.card W ≤ Fintype.card V ∧ Input K x y r ∧ NoBridge K := by
  classical
  have he : ∃ m, Orders r m := ⟨_,V,_,_,G,a,b,rfl,h⟩
  obtain ⟨W,t,d,K,x,y,hw,hk⟩ := Nat.find_spec he
  have hu : Fintype.card W ≤ Fintype.card V :=
    hw.trans_le (Nat.find_min' he ⟨V,_,_,G,a,b,rfl,h⟩)
  exact ⟨W,t,d,K,x,y,hu,hk,hk.no_bridge fun _ hu => hw.trans_le (Nat.find_min' he hu)⟩

end FracDenom.Theta
