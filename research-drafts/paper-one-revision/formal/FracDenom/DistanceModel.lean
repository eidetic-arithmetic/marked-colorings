/-
Endpoint costs on both chains, read from the same graph.
The exact comparison price depends only on the recurrence step.
-/
import FracDenom.DistanceParallel

open SimpleGraph Finset
namespace FracDenom.Distance
open Changes Girth

variable {V : Type} {G : SimpleGraph V} {x y : V} {D p q s n z e : ℕ}
    {a b : ℕ → ℕ}

theorem Placed.count (h : Placed D p a b G x y) (s e z : ℕ) :
    pairCount G x y s (ordinary p s+e) z ↔
      z ≤ s ∧ a s ≤ z+left D*e ∧ z+b s ≤ s+right D*e := by
  by_cases hz : z ≤ s
  · let Ω := Fin (ordinary p s+e)
    have he : Fintype.card Ω = ordinary p s+e := Fintype.card_fin _
    have hn : 2*s ≤ Fintype.card Ω := by rw [he,ordinary]; omega
    obtain ⟨A,_,ha,_,_⟩ := Distant.two_sets hn
    obtain ⟨B,hb,hz'⟩ := target_of_size A ha hn hz
    have hh := (PairSets.iff ha hb).symm.trans (h.named ha hb he)
    rw [and_iff_right hz]
    rwa [he,hz'] at hh
  exact iff_of_false (fun k => hz (k.bounded ())) (fun k => hz k.1)

theorem Placed.full (h : Placed D p a b G x y) :
    pairCount G x y s n z ↔ z ≤ s ∧ ordinary p s ≤ n ∧
      a s ≤ z+left D*(n-ordinary p s) ∧ z+b s ≤ s+right D*(n-ordinary p s) := by
  by_cases hn : ordinary p s ≤ n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h.count,Nat.add_sub_cancel_left,and_iff_right hn]
  refine iff_of_false (fun k => hn (h.floor ?_)) (fun k => hn k.2.1)
  obtain ⟨A,i,_,f,he,_⟩ := k
  exact ⟨A,i,he,⟨f⟩⟩

variable [Fintype V]

theorem Placed.price (h : Placed D p a b G x y) (s : ℕ) : foldPrice G s = ordinary p s := by
  apply le_antisymm _ (h.floor (foldPrice.has G s))
  have ht := h.schedule.cap s
  obtain ⟨A,i,_,f,he,_⟩ := (h.count s 0 (a s)).mpr (by simp; omega)
  exact HasFold.bound ⟨A,i,by simpa using he,⟨f⟩⟩

theorem Placed.optimal (h : Placed D p a b G x y) (s z : ℕ) :
    pairCount G x y s (foldPrice G s) z ↔ a s ≤ z ∧ z+b s ≤ s := by
  rw [h.price,h.full]
  simp
  omega

theorem pair_of_targets (hp : 2 ≤ D)
    (h : Placed D (q*2) (target q (left D) a) (target q (right D) b) G x y) :
    Pair G x y a b := by
  classical
  have hx := h.far.ne (by omega)
  have hn : ¬G.Adj x y := fun e => (show 1 < D by omega).not_ge (h.far (.cons e .nil))
  obtain ⟨hu,hv⟩ := bounds hp
  refine ⟨hx,hn,fun s => ?_,fun s => ?_⟩
  · apply eq_of_forall_ge_iff
    intro n
    have he := h.schedule.cap s
    rw [foldPrice.le,← pairCount.join_iff hx,h.full,h.price,zero_add,zero_add,target_ceil hu]
    omega
  apply eq_of_forall_ge_iff
  intro n
  have he := h.schedule.cap s
  rw [foldPrice.le,← identified hx hn,h.full,h.price,add_le_add_iff_left,target_ceil hv]
  omega

def Possible (D : ℕ) (a b : ℕ → ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
    G.Connected ∧ Far G D x y ∧ Pair G x y a b

def Exact (D : ℕ) (a b : ℕ → ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
    G.Connected ∧ Far G D x y ∧ (∃ t : G.Walk x y, t.length = D) ∧ Pair G x y a b

theorem Plan.build (h : Plan D q a b) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
      Placed D (q*2) (target q (left D) a) (target q (right D) b) G x y ∧ Pair G x y a b := by
  obtain ⟨V,i,G,x,y,k⟩ := intervals h.distance h.targets
  exact ⟨V,i,G,x,y,k,pair_of_targets h.distance k⟩

theorem Plan.exact (h : Plan D q a b) : Exact D a b := by
  obtain ⟨V,i,G,x,y,k,hk⟩ := h.build
  exact ⟨V,i,G,x,y,k.connected,k.far,k.path,hk⟩

theorem Exact.possible (h : Exact D a b) : Possible D a b := by
  obtain ⟨V,i,G,x,y,hg,hf,_,hp⟩ := h
  exact ⟨V,i,G,x,y,hg,hf,hp⟩

theorem classify (hD : 2 ≤ D) : Possible D a b ↔ ∃ q, Plan D q a b := by
  constructor
  · rintro ⟨V,i,G,x,y,hg,hf,hp⟩
    exact plan hp hD hf hg
  rintro ⟨q,h⟩
  exact h.exact.possible

theorem exact_iff (hD : 2 ≤ D) : Exact D a b ↔ Possible D a b := by
  refine ⟨Exact.possible,fun h => ?_⟩
  obtain ⟨q,k⟩ := (classify hD).mp h
  exact k.exact

end FracDenom.Distance
