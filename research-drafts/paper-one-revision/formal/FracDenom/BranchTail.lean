/-
Pad to exact order with a path. Every original list is retained,
and the girth bound also holds after closing the marked edge.
-/
import FracDenom.BranchForce
import FracDenom.GirthChain

open SimpleGraph Finset
namespace FracDenom.Branch
open Series Girth ColoringTransport

variable {V Ω : Type} {s n m d g u v : ℕ} {G : SimpleGraph V} {x y : V}

theorem path_fold (m s : ℕ) : HasFold (pathGraph m) s (2*s) := by
  let e (x : Fin m) : Fin s ↪ Fin 2 × Fin s :=
    ⟨fun i => (⟨x.val%2,by omega⟩,i),fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨Fin 2 × Fin s,inferInstance,by simp,⟨⟨fun x => univ.map (e x),
    fun _ => by simp,?_⟩⟩⟩
  intro x y h
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,_,he⟩ := mem_map.mp hb
  have h₁ : y.val%2 = x.val%2 := congrArg (fun z : Fin 2 × Fin s => z.1.val) he
  rw [pathGraph_adj] at h
  omega

theorem path_degree (m : ℕ) : DegLE (pathGraph m) 2 := by
  intro x
  let f (y : Fin m) := decide (y.val < x.val)
  have hi : Set.InjOn f ((pathGraph m).neighborSet x) := by
    intro y hy z hz e
    simp only [f,decide_eq_decide] at e
    rw [mem_neighborSet,pathGraph_adj] at hy hz
    omega
  rw [← hi.ncard_image]
  exact (Set.ncard_le_card _).trans (by simp)

theorem path_wide (m g : ℕ) : g ≤ (pathGraph m).egirth := by
  apply by_rank _ Fin.val
  intro x y z e f u v
  rw [pathGraph_adj] at e f
  omega

abbrev Long (V : Type) (m : ℕ) := Vertex V (0 : Fin (m+1))
def old (V : Type) (m : ℕ) : V ↪ Long V m := left V 0

def tail (G : SimpleGraph V) (x : V) (m : ℕ) : SimpleGraph (Long V m) :=
  Series.graph G (pathGraph (m+1)) x 0

theorem add_order [Fintype V] (m : ℕ) : Fintype.card (Long V m) = Fintype.card V + m := by
  apply Nat.add_right_cancel (m := 1)
  rw [Series.order,Fintype.card_fin,add_assoc]

theorem add_lists [Fintype Ω] [DecidableEq Ω] (x : V) (m : ℕ) (hn : 2*s ≤ Fintype.card Ω)
    (f : Fold G Ω s) : ∃ u : Fold (tail G x m) Ω s, ∀ z, u.colors (old V m z) = f.colors z := by
  obtain ⟨q,hq⟩ := ((path_fold (m+1) s).pad hn).prescribe rfl 0 (f.size x)
  obtain ⟨u,hu,_⟩ := Series.combine f q hq.symm
  exact ⟨u,hu⟩

theorem add_le (x y : V) (m : ℕ) :
    tail G x m ⊔ edge (old V m x) (old V m y) ≤ tail (G ⊔ edge x y) x m := by
  refine sup_le (sup_le_sup_right (embed_mono _ le_sup_left) _) ?_
  intro i j hij
  rcases ((edge_adj ..).mp hij).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (map_adj_apply.mpr (Or.inr ((edge_adj ..).mpr
      ⟨Or.inl ⟨rfl,rfl⟩,fun e => hij.ne (congrArg _ e)⟩)))
  · exact Or.inl (map_adj_apply.mpr (Or.inr ((edge_adj ..).mpr
      ⟨Or.inr ⟨rfl,rfl⟩,fun e => hij.ne (congrArg _ e)⟩)))

theorem Fixed.more [Fintype V] [DecidableEq V] (h : Fixed G x y u v d g) (m : ℕ) :
    Fixed (tail G x m) (old V m x) (old V m y) u v (d+2) g := by
  refine ⟨(old V m).injective.ne h.distinct,fun e => h.missing (left_adj e),
    Series.connected _ _ _ _ h.connected (connected_pathGraph_add_one _),?_,
    attach_wide h.wide (path_wide ..) _ _,?_,?_,?_⟩
  · exact DegLE.mono (add_le ..) (Series.degree (DegLE.of_le (by omega) h.degree)
      (DegLE.of_le (by omega) (path_degree _)) (Nat.add_le_add (h.degree x) (path_degree _ _)))
  · apply le_fracChromaticNumber
    intro f
    let r := Series.one G (pathGraph (m+1)) x 0
    exact h.lower.trans ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
      (pullFrac_weight _ _ _))
  · exact (Series.fold_iff x 0).mpr ⟨h.hit,(path_fold _ v).pad (by omega)⟩
  · intro Ω _ _ s hn f
    exact h.count hn (f.pull (old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e)))

end FracDenom.Branch
