/-
Distance from a nonempty family of centers. Each positive
level can pay for its own parent edges.
-/
import FracDenom.BallRoutes

open SimpleGraph
namespace FracDenom.Balls

variable {V I : Type} {G : SimpleGraph V} {a : I → V} {d : V → ℕ}
    {x y : V} {L t : ℕ}

structure Levels (G : SimpleGraph V) (a : I → V) (d : V → ℕ) : Prop where
  attained : ∀ v, ∃ i, G.dist v (a i) = d v
  below : ∀ v i, d v ≤ G.dist v (a i)
  connected : G.Connected

theorem levels [Fintype I] [Nonempty I] (hc : G.Connected) (a : I → V) :
    ∃ d, Levels G a d := by
  have h (v : V) : ∃ i, ∀ j, G.dist v (a i) ≤ G.dist v (a j) := by
    obtain ⟨i,_,hi⟩ := (Finset.univ : Finset I).exists_min_image
      (fun j => G.dist v (a j)) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose f hf using h
  exact ⟨fun v => G.dist v (a (f v)),fun v => ⟨f v,rfl⟩,hf,hc⟩

theorem Levels.zero (h : Levels G a d) (i : I) : d (a i) = 0 :=
  Nat.eq_zero_of_le_zero ((h.below (a i) i).trans_eq G.dist_self)

theorem Levels.root (h : Levels G a d) (hx : d x = 0) : ∃ i, x = a i := by
  obtain ⟨i,hi⟩ := h.attained x
  exact ⟨i,h.connected.dist_eq_zero_iff.mp (hi.trans hx)⟩

theorem Levels.step (h : Levels G a d) (e : G.Adj x y) : d y ≤ d x+1 := by
  obtain ⟨i,hi⟩ := h.attained x
  refine (h.below y i).trans ((h.connected.dist_triangle (v := x)).trans_eq ?_)
  rw [dist_eq_one_iff_adj.mpr e.symm,hi,add_comm]

theorem Levels.down (h : Levels G a d) (hx : 0 < d x) :
    ∃ y, G.Adj x y ∧ d y < d x := by
  obtain ⟨i,hi⟩ := h.attained x
  obtain ⟨w,hw⟩ := h.connected.exists_walk_length_eq_dist x (a i)
  have hlen := hw.trans hi
  generalize ha : a i = v at w hlen hi
  cases w with
  | nil => simp at hlen;omega
  | @cons u v z e w =>
    refine ⟨_,e,lt_of_le_of_lt ?_ (show w.length < d x by rw [← hlen,Walk.length_cons];omega)⟩
    refine le_trans (h.below v i) ?_
    rw [ha];exact dist_le w

def Outside (G : SimpleGraph V) (a : I → V) (L : ℕ) :=
  {v | ∀ i, L < G.dist v (a i)}

theorem Levels.outside (h : Levels G a d) (ht : L < t) :
    {v | t ≤ d v} ⊆ Outside G a L :=
  fun _ hv i => (ht.trans_le hv).trans_le (h.below _ i)

end FracDenom.Balls
