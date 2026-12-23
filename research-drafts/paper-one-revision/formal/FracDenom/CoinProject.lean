/-
Recover the possible sums, with all the exterior lists free.
The two inner lists can use one of the original corners as anchor.
-/
import FracDenom.CoinCost
import FracDenom.RouteClassify

open Finset
namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange Quota

variable {T : Finset ℕ} {n m x : ℕ}

theorem project (T : Finset ℕ) (m : ℕ) :
    m ∈ AddSubmonoid.closure (T : Set ℕ) ↔ ∃ x, (m,x) ∈ sums T := by
  have e : (sums T).map (AddMonoidHom.fst ℕ ℕ) = AddSubmonoid.closure (T : Set ℕ) := by
    rw [sums, AddMonoidHom.map_mclosure,Set.image_image]
    simp
  rw [← e, AddSubmonoid.mem_map]
  constructor
  · rintro ⟨⟨a,x⟩,g,rfl⟩
    exact ⟨x,g⟩
  rintro ⟨x,g⟩
  exact ⟨(m,x),g,rfl⟩

theorem terms (e : ∀ p ∈ T, 1 < p) (v : (m,x) ∈ sums T) : 2*x ≤ m := by
  refine AddSubmonoid.closure_induction (motive := fun a _ => 2*a.2 ≤ a.1)
    ?_ (by decide) ?_ v
  · rintro _ ⟨p,hp,rfl⟩
    exact e p hp
  intro a b _ _ h g
  simp only [Prod.fst_add,Prod.snd_add,mul_add]
  exact Nat.add_le_add h g

theorem start {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (X : State Ω k) (g : 2*x ≤ m) :
    ∃ A B, Mode m X A B ∧ gap X A = gap X B+x ∧ meet A B = 2*m := by
  obtain ⟨B,w⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω) (by omega : 2*m ≤ k) X
  obtain ⟨R,r,a,i⟩ := take_in (A := X.val) (S := B.val) (a := x) (b := m)
    (by omega) (by rw [← meet]; omega) (by rw [← meet,B.property]; omega)
  have u := card_union_add_card_inter X.val B.val
  rw [X.property,B.property,← meet] at u
  obtain ⟨P,p,b⟩ := exists_subset_card_eq (show m ≤ (univ \ (X.val ∪ B.val)).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have d := disjoint_union_left.mp (diff_left p)
  obtain ⟨A,l,h⟩ := deal (A := B) r d.2 a b
  have t := l.tally X
  rw [disjoint_iff_inter_eq_empty.mp d.1,card_empty] at t
  rw [gap_comm] at h
  have := gap_add X A
  have := gap_add X B
  have := gap_add A B
  exact ⟨A,B,⟨by omega,by omega,h.le,l.shrink d.1⟩,by omega,by omega⟩

theorem Checks.close (c : Checks (sums T) n) (e : ∀ p ∈ T, 0 < p) :
    Gate (fun m => m ∈ AddSubmonoid.closure (T : Set ℕ)) (n+4) := by
  by_cases v : 1 ∈ T
  · have u : (fun m => m ∈ AddSubmonoid.closure (T : Set ℕ)) = fun _ : ℕ => True := by
      funext m
      apply propext
      rw [iff_true]
      have h : 1 ∈ AddSubmonoid.closure (T : Set ℕ) := AddSubmonoid.subset_closure v
      simpa using (AddSubmonoid.closure (T : Set ℕ)).nsmul_mem h m
    rw [u]
    exact allow.grow (by omega)
  have p := (c.plan.second (t := .low 2) (by decide)).second (t := .high 2) (by decide)
  refine Scheme.edit ?_ ((p.node blank blank).turn.node blank blank)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨A,⟨B,⟨a,b,x,t,_⟩,_,_⟩,_,_⟩
    change meet A B ≤ 2*m at a
    change 2*m ≤ meet A B at b
    have : gap A B = m := by unfold gap; omega
    exact (project T m).mpr ⟨x,this ▸ t⟩
  intro h
  obtain ⟨x,t⟩ := (project T m).mp h
  have s : ∀ u ∈ T, 1 < u := fun u g => by
    have := e u g
    have r : u ≠ 1 := fun f => v (f ▸ g)
    omega
  obtain ⟨A,B,g,a,b⟩ := start hn hk X (terms s t)
  have f : gap A B = m := by unfold gap; omega
  exact ⟨A,⟨B,⟨b,b.symm,x,by rwa [f],a,fun _ => g⟩,trivial,trivial⟩,trivial,trivial⟩

end FracDenom.Coins
