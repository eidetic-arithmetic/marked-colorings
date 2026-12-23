/-
Count the replacement vertices and assemble the internal graphs.
The degree bound is additive in the internal and external bounds.
-/
import FracDenom.CanopyBridge

open Finset SimpleGraph
namespace FracDenom.Canopy
open Girth Rings

variable {V : Type} {p k b g D : ℕ} {S : Finset V} {R F : SimpleGraph V}
    {B : V → Slot V}

noncomputable def charge (R : SimpleGraph V) (S : Finset V) (p g D : ℕ) [Fintype V] :=
  Fintype.card V + 8*p^2*(S.card*(D+1)^g + ∑ v ∈ S, (R.neighborSet v).ncard)

theorem layout [Fintype V] (h : Ratio p k) (R : SimpleGraph V) (S : Finset V) (g D : ℕ) :
    ∃ B : V → Slot V, Layout R S p k g D B ∧ Fintype.card (Hub B) ≤ charge R S p g D := by
  classical
  let c (v : V) := 8*p^2*((D+1)^g+(R.neighborSet v).ncard)
  have ex (v : V) : ∃ a : Slot V, CanInstall p k g D (v ∈ S) a ∧
      (v ∉ S → Subsingleton a.X) ∧
      (v ∈ S → ∀ x, R.Adj v x → ∀ y, R.Adj v y →
        a.atPort (some x) = a.atPort (some y) → x = y) ∧
      Fintype.card a.X ≤ 1 + if v ∈ S then c v else 0 := by
    by_cases hv : v ∈ S
    · obtain ⟨a,hi,hc,he⟩ := large h g D (nbr R v)
      rw [card_nbr] at hc
      refine ⟨a,by rw [eq_true hv]; exact hi,fun f => (f hv).elim,?_,?_⟩
      · exact fun _ x e y f => he x (mem_nbr.mpr e) y (mem_nbr.mpr f)
      · rw [hc,ite_eq_left hv]
        exact Nat.le_add_left ..
    · exact ⟨single V,by rw [eq_false hv]; exact small p k g D V,
        fun _ => (inferInstance : Subsingleton Unit),
        fun f => (hv f).elim,by simp [single,hv]; exact Fintype.card_unit.le⟩
  choose B hi hp he hc using ex
  refine ⟨B,⟨hi,hp,he⟩,?_⟩
  unfold Hub
  rw [Fintype.card_sigma]
  apply (sum_le_sum (s := univ) (fun v _ => hc v)).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [charge,c,← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,le_refl]

abbrev Blocks (B : V → Slot V) := ∀ v, SimpleGraph (B v).X

def inside (B : V → Slot V) (J : Blocks B) : SimpleGraph (Hub B) where
  Adj x y := ∃ v, ((J v).map (attach B v)).Adj x y
  symm := ⟨fun _ _ h => by obtain ⟨v,e⟩ := h; exact ⟨v,e.symm⟩⟩
  loopless := ⟨fun _ h => by obtain ⟨_,e⟩ := h; exact e.ne rfl⟩

def net (B : V → Slot V) (J : Blocks B) (F : SimpleGraph V) := bridge B F ⊔ inside B J

variable {J : Blocks B}

theorem inner (F : SimpleGraph V) (v : V) {x y : (B v).X} (h : (J v).Adj x y) :
    (net B J F).Adj (attach B v x) (attach B v y) := Or.inr ⟨v,map_adj_apply.mpr h⟩

theorem net_mono (J : Blocks B) (h : F ≤ R) : net B J F ≤ net B J R :=
  sup_le_sup_right (bridge_mono _ h) _

theorem net_edge (J : Blocks B) (F : SimpleGraph V) (v w : V) :
    net B J (F ⊔ edge v w) = net B J F ⊔ edge (pin B v w) (pin B w v) := by
  rw [net,net,bridge_edge,sup_right_comm]

theorem read_edge (J : Blocks B) (F : SimpleGraph V) (v w : V) :
    (net B J F).Adj (pin B v w) (pin B w v) ↔ F.Adj v w := by
  refine ⟨?_,fun h => Or.inl (cross _ h)⟩
  rintro (e|⟨z,hz⟩)
  · exact e.1
  obtain ⟨x,y,hxy,hx,hy⟩ := (map_adj ..).mp hz
  have e : v = w := (congrArg Sigma.fst hx).symm.trans (congrArg Sigma.fst hy)
  exact (hz.ne (by rw [e])).elim

theorem deg_net [Fintype V] (hb : DegLE (bridge B R) (max 1 b))
    (hj : ∀ v, DegLE (J v) (limit p)) : DegLE (net B J R) (degree p b) := by
  intro x
  have hs : (inside B J).neighborSet x ⊆ ((J x.1).map (attach B x.1)).neighborSet x := by
    rintro y ⟨v,hv⟩
    obtain ⟨a,-,-,ha,-⟩ := (map_adj ..).mp hv
    have h : v = x.1 := congrArg Sigma.fst ha
    subst v
    exact hv
  rw [net,neighborSet_sup]
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add (hb x)
    ((Set.ncard_le_ncard hs (Set.toFinite _)).trans (DegLE.map _ (hj x.1) _)))

theorem add_block [DecidableEq V] (v : V) (h : J v = ⊥) (Q : SimpleGraph (B v).X) :
    net B (Function.update J v Q) R = net B J R ⊔ Q.map (attach B v) := by
  have he : inside B (Function.update J v Q) = inside B J ⊔ Q.map (attach B v) := by
    apply le_antisymm
    · rintro x y ⟨w,e⟩
      by_cases hw : w = v
      · subst w
        rw [Function.update_self] at e
        exact Or.inr e
      rw [Function.update_of_ne hw] at e
      exact Or.inl ⟨w,e⟩
    · refine sup_le ?_ ?_
      · rintro x y ⟨w,e⟩
        by_cases hw : w = v
        · subst w
          rw [h] at e
          obtain ⟨a,b,f,-⟩ := (map_adj ..).mp e
          exact False.elim f
        exact ⟨w,by rw [Function.update_of_ne hw]; exact e⟩
      · exact fun _ _ e => ⟨v,by rw [Function.update_self]; exact e⟩
  rw [net,net,he,sup_assoc]

end FracDenom.Canopy
