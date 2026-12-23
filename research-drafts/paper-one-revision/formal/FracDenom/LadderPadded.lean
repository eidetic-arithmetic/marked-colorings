/-
Both graphs use one extra path in the same place. Preserve their
odd girth by retraction, even when its length is even.
-/
import FracDenom.LadderOutput

open SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned NoBridge TwoConnected Input)
open PlanarEmbed PlanarTileGrid

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D n : ℕ} {R : ℝ} {a b : V} {t : Slots V}

omit [Fintype V] [DecidableEq V] in
theorem pad_join (D : ℕ) (G : SimpleGraph V) (t : Slots V) (v : V) (n : ℕ) (ha : a ≠ b) :
    pad D G t v n ⊔ edge (.inl (point D t a b)) (.inl (point D t b a)) =
      pad D (G ⊔ edge a b) t v n := by
  unfold pad
  rw [net_join,Ear.graph_join _ _ _ _ (fun e => ha (congrArg Prod.fst e))]

theorem padded (hd : 0 < D)
    (h : Output D (net D G t) (point D t a b) (point D t b a) R) (v : V)
    (hn : 6*D+2 ≤ n) :
    Output D (pad D G t v n) (.inl (point D t a b)) (.inl (point D t b a)) R := by
  have hab : a ≠ b := fun e => h.ne (by rw [e])
  let K := net D (G ⊔ edge a b) t
  have hK : K = net D G t ⊔ edge (point D t a b) (point D t b a) := net_join D G t a b
  have hj : K.Adj (v,earA D) (v,earB D) := local_iff.mpr (ear_edge hd)
  have hg : DegLE K 3 := hK.symm ▸ h.degree
  have hw : ((4*D+4:ℕ) : ℕ∞) ≤ K.egirth := by rw [hK]; exact h.wide
  have ho : Two.First K (3*D+1) := by rw [hK]; exact h.extra
  have he := returns hd G t v hn
  have hr := returns hd (G ⊔ edge a b) t v hn
  have hc : fracChromaticNumber (pad D (G ⊔ edge a b) t v n) =
      fracChromaticNumber (net D G t ⊔ edge (point D t a b) (point D t b a)) :=
    hr.chi.trans (congrArg fracChromaticNumber hK)
  refine ⟨fun e => h.ne (Sum.inl.inj e),fun e => h.missing ((Ear.old_iff (by omega)).mp e),
    ?_,?_,?_,back he h.odd,?_,he.chi.trans h.before,?_,?_⟩ <;> rw [pad_join _ _ _ _ _ hab]
  · exact Ear.plane (by rw [net_join]; exact h.plane) hj (by omega)
  · exact Ear.degree n hg hj.ne (spare hd _ _ _ _ (.inl rfl)) (spare hd _ _ _ _ (.inr rfl))
  · exact Ear.wide _ _ hw (by omega)
  · exact back hr ho
  · rw [hc]; exact h.rises
  · rw [hc]; exact h.small

theorem path (hd : 0 < D) (h : Input G a b R) (hc : NoBridge G) (hn : 6*D+2 ≤ n) :
    ∃ (H : SimpleGraph (Ear.Vertex (Site D V) n)) (x y : Ear.Vertex (Site D V) n),
      Output D H x y R ∧ TwoConnected H ∧ TwoConnected (H ⊔ edge x y) := by
  obtain ⟨t,ht,h'⟩ := replacement hd h
  refine ⟨_,_,_,padded hd h' a hn,retained hd hc (ht.mono le_sup_left) a (by omega),?_⟩
  rw [pad_join _ _ _ _ _ h.ne]
  exact retained hd (hc.mono le_sup_left) ht a (by omega)

end FracDenom.Ladder
