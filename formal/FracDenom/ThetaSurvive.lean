/-
Connectivity after deletion of any one vertex. Equalities of
predicates along edges provide a convenient cut formulation.
-/
import FracDenom.ThetaCore

open SimpleGraph
namespace FracDenom.Theta

variable {V : Type} {G : SimpleGraph V} {t : Slots V}

def Survives (G : SimpleGraph V) := ∀ z : V, ∀ P : V → Prop,
  (∀ x y, x ≠ z → y ≠ z → G.Adj x y → (P x ↔ P y)) →
  ∀ x y, x ≠ z → y ≠ z → (P x ↔ P y)

theorem Survives.pre (h : Survives G) (z : V) :
    (G.induce {x | x ≠ z}).Preconnected := by
  let S := {x | x ≠ z}
  intro a b
  let P (x : V) := ∀ hx : x ≠ z, (G.induce S).Reachable a ⟨x,hx⟩
  have step (x y : V) (hx : x ≠ z) (hy : y ≠ z) (e : G.Adj x y) : P x → P y :=
    fun hp _ => (hp hx).trans ((show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e).reachable)
  have hp := h z P (fun x y hx hy e => ⟨step x y hx hy e,step y x hy hx e.symm⟩)
  exact (hp a b a.2 b.2).mp (fun _ => .rfl) b.2

theorem Survives.connected (h : Survives G) {z x : V} (hx : G.Adj z x) :
    (G.induce {y | y ≠ z}).Connected :=
  @Connected.mk _ _ (h.pre z) ⟨⟨x,hx.ne.symm⟩⟩

def pivot (z : Pin) : Pin := if z = 4 then 5 else 4

def ranks : Pin → Pin → ℕ :=
  ![![0,5,3,1,0,4,6,2,1,2,3,4],
    ![1,0,3,1,0,4,2,2,1,2,3,4],
    ![1,3,0,1,0,4,2,2,1,2,3,4],
    ![1,3,5,0,0,4,2,6,1,2,3,4],
    ![3,1,1,3,0,0,2,2,4,3,2,1],
    ![1,3,3,1,0,0,2,2,1,2,3,4],
    ![1,5,3,1,0,4,0,2,1,2,3,4],
    ![1,3,5,1,0,4,2,0,1,2,3,4],
    ![1,3,3,1,0,4,2,2,0,7,6,5],
    ![1,3,3,1,0,4,2,2,1,0,6,5],
    ![1,3,3,1,0,4,2,2,1,2,0,5],
    ![1,3,3,1,0,4,2,2,1,2,3,0]]

set_option maxRecDepth 5000 in
theorem ranks_down : ∀ z x : Pin, x ≠ z → x ≠ pivot z →
    ∃ y : Pin, y ≠ z ∧ block.Adj x y ∧ ranks z y < ranks z x := by decide

theorem block_survives : Survives block := by
  intro z P he
  have all (n : ℕ) (x : Pin) (hx : x ≠ z) (hn : ranks z x ≤ n) : P x ↔ P (pivot z) := by
    induction n generalizing x with
    | zero =>
      by_cases h : x = pivot z
      · rw [h]
      obtain ⟨y,_,_,hy⟩ := ranks_down z x hx h
      omega
    | succ n ih =>
      by_cases h : x = pivot z
      · rw [h]
      obtain ⟨y,h₁,h₂,h₃⟩ := ranks_down z x hx h
      exact (he _ _ hx h₁ h₂).trans (ih _ h₁ (by omega))
  exact fun x y hx hy => (all _ _ hx le_rfl).trans (all _ _ hy le_rfl).symm

theorem every_cell (z : Site V) (P : Site V → Prop)
    (he : ∀ x y, x ≠ z → y ≠ z → (net G t).Adj x y → (P x ↔ P y))
    (v : V) (i j : Pin) (hi : (v,i) ≠ z) (hj : (v,j) ≠ z) : P (v,i) ↔ P (v,j) := by
  classical
  obtain ⟨k,hk,hl,hz⟩ : ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ l, l ≠ k → (v,l) ≠ z := by
    by_cases a : v = z.1
    · exact ⟨z.2,fun h => hi (Prod.ext a h),fun h => hj (Prod.ext a h),
        fun _ hn e => hn (congrArg Prod.snd e)⟩
    obtain ⟨k,hk,hl⟩ := (show ∀ i j : Pin, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
    exact ⟨k,hk,hl,fun _ _ e => a (congrArg Prod.fst e)⟩
  exact block_survives k (fun p => P (v,p))
    (fun _ _ ha hb e => he _ _ (hz _ ha) (hz _ hb) (local_iff.mpr e)) i j hk hl

theorem survives (h : NoBridge G) (ht : Assigned G t) : Survives (net G t) := by
  classical
  intro z P he
  obtain ⟨b,hb⟩ : ∃ b, ∀ x y, G.Adj x y → point t x y = z → x = z.1 ∧ y = b := by
    by_cases hex : ∃ b, G.Adj z.1 b ∧ point t z.1 b = z
    · obtain ⟨b,ha,hb⟩ := hex
      refine ⟨b,fun x y e hy => ?_⟩
      have hx : x = z.1 := congrArg Prod.fst hy
      subst x
      exact ⟨rfl,ht _ _ _ e ha (pin_inj (congrArg Prod.snd (hy.trans hb.symm)))⟩
    · refine ⟨z.1,fun x y e hy => ?_⟩
      have hx : x = z.1 := congrArg Prod.fst hy
      subst x
      exact (hex ⟨_,e,hy⟩).elim
  let k := pivot z.2
  have hk (x : V) : (x,k) ≠ z := fun e =>
    (show ∀ i, pivot i ≠ i by decide) _ (congrArg Prod.snd e)
  let R (x : V) := P (x,k)
  have hc (x y : V) (e : G.Adj x y) (hn : ¬ Ends x y z.1 b) : R x → R y := by
    have hx : point t x y ≠ z := fun e' => hn (Or.inl (hb x y e e'))
    have hy : point t y x ≠ z := fun e' => hn (Or.inr (hb y x e.symm e').symm)
    exact ((every_cell z P he x _ _ (hk x) hx).trans ((he _ _ hx hy (point_iff.mpr e)).trans
      (every_cell z P he y _ _ hy (hk y)))).mp
  have hh := h z.1 b R hc
  rintro ⟨x,i⟩ ⟨y,j⟩ hx hy
  exact (every_cell z P he x i k hx (hk x)).trans
    ((show R x ↔ R y from ⟨hh x y,hh y x⟩).trans (every_cell z P he y k j (hk y) hy))

end FracDenom.Theta
