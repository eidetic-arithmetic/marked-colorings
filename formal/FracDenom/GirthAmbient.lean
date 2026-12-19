/-
Add sparse links inside an ambient graph. Capacity is local to
the new links, and distance is always measured in the union.
-/
import FracDenom.GirthSparse

open Finset SimpleGraph Classical
namespace FracDenom.Girth

variable {V W P : Type} {p n g D r : ℕ}

theorem embed_mono (f : V ↪ W) {G H : SimpleGraph V} (e : G ≤ H) :
    G.map f ≤ H.map f := by
  intro x y he
  obtain ⟨a,b,h,rfl,rfl⟩ := (map_adj f G x y).mp he
  exact map_adj_apply.mpr (e h)

theorem embed_extra (f : V ↪ W) (G : SimpleGraph V) (x y : V) :
    (G ⊔ edge x y).map f ≤ G.map f ⊔ edge (f x) (f y) := by
  intro a b he
  obtain ⟨i,j,h,rfl,rfl⟩ := (map_adj f _ _ _).mp he
  rcases h with h|h
  · exact Or.inl (map_adj_apply.mpr h)
  apply Or.inr
  rw [edge_adj]
  refine ⟨?_,f.injective.ne h.ne⟩
  rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

variable [Fintype P] [Fintype V]

theorem ambient (hP : Fintype.card P ≤ p) (hp : 0 < p) (R : SimpleGraph P)
    (hr : (D+1)^g ≤ r) (hn : n = 8*p*r)
    (A : SimpleGraph V) (f : Point P n ↪ V) (ha : g ≤ A.egirth)
    (hd : ∀ J : SimpleGraph (Point P n), DegLE J (limit p) → DegLE (A ⊔ J.map f) D) :
    ∃ G : SimpleGraph (Point P n), Links R p G ∧ DegLE G (limit p) ∧
      g ≤ (A ⊔ G.map f).egirth := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hn' : 0 < n := by rw [hn]; positivity
  let inv (s : Finset (Request P n p)) (v : State P n) :=
    Ready 0 s v ∧ g ≤ (A ⊔ v.G.map f).egirth
  have init : inv univ (initial P n) := by
    refine ⟨begin_at hP 0 n,ha.trans (egirth_anti (sup_le le_rfl ?_))⟩
    intro x y h
    obtain ⟨i,j,h,-,-⟩ := (map_adj f _ _ _).mp h
    exact False.elim h
  have goal : ∃ v, inv ∅ v ∧ ∀ e ∈ cuts R p n, ¬ fails v e := by
    refine avoid_of_sum (cuts R p n) fails rate (Fin n) inv
      (rate_nn hp) ?_ init (total_risk hP hp hn' R)
    intro t s ht v h
    have hv : Ready 0 (insert t s) v := by convert h.1 using 3
    let U := A ⊔ v.G.map f
    obtain ⟨S,hS,hf⟩ := small_ball (hd _ hv.degree) g (f (source t))
    let T := univ.filter (fun x => f x ∈ S)
    have hT : T.card ≤ r := by
      refine le_trans ?_ (hS.trans hr)
      exact card_le_card_of_injOn f (fun _ e => (mem_filter.mp e).2) f.injective.injOn
    obtain ⟨B,hb,hv'⟩ := hv.exclude hp hn hT t
    have hh : 8*r ≤ n := by rw [hn]; gcongr; exact Nat.le_mul_of_pos_right _ hp
    refine ⟨B,v.next t,card_pos.mp (by omega),?_,fun _ he =>
      child_bound hp hr' hn hb t (mem_cuts.mp he)⟩
    intro b he
    refine ⟨hv.next ht (hv' b he).1 (fun _ => Nat.zero_le _),?_⟩
    have hs : f (target t b) ∉ S :=
      fun hj => (hv' b he).2 (mem_filter.mpr ⟨mem_univ _,hj⟩)
    have far : Far U g (f (source t)) (f (target t b)) :=
      fun w => (Nat.le_succ _).trans (hf _ hs w)
    apply le_trans (far.add h.2)
    apply egirth_anti
    unfold U
    rw [sup_assoc]
    exact sup_le_sup_left (embed_extra ..) A
  obtain ⟨v,⟨hv,hw⟩,he⟩ := goal
  exact ⟨_,links_of_not_missed (fun e h => he e (mem_cuts.mpr h)),
    DegLE.mono inf_le_left hv.degree,
    hw.trans (egirth_anti (sup_le_sup_left (embed_mono f inf_le_left) _))⟩

end FracDenom.Girth
