/-
Closing a chain with an arbitrary padding path of length at
least four. The switch may be open or closed on that same graph.
-/
import FracDenom.HalfLink

open SimpleGraph Finset
namespace FracDenom.Halves
open Excess Seam

variable {V Ω : Type} {G : SimpleGraph V} {t k n : ℕ} {x y : V}

theorem extend (F : V → State Ω k) (h : Valid G apart F)
    (ht : Ladder.Trip apart (n+1) (F x) (F y)) :
    ∃ R, Valid (Ear.graph G x y n) apart R ∧ ∀ i, R (.inl i) = F i := by
  obtain ⟨f,hf,hg,hs⟩ := ht
  let R : Ear.Vertex V n → State Ω k := Sum.elim F (fun j => f (j.val+1))
  have hr (i : ℕ) (hi : i ≤ n+1) : R (Ear.row x y n i) = f i := by
    by_cases he : i = 0
    · rw [he,Ear.start]; exact hf.symm
    by_cases hu : i ≤ n
    · rw [Ear.at_interior (by omega) hu]
      exact congrArg f (show i-1+1 = i by omega)
    rw [show i = n+1 by omega,Ear.finish]
    exact hg.symm
  have hn (i) (hi : i ≤ n) :
      apart (R (Ear.row x y n i)) (R (Ear.row x y n (i+1))) := by
    rw [hr _ (by omega),hr _ (by omega)]
    exact hs _ (by omega)
  refine ⟨R,?_,fun _ => rfl⟩
  intro a b e
  rcases Ear.kinds e with ⟨_,_,g,rfl,rfl⟩|⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact h g
  · exact hn i hi
  · exact sym _ _ (hn i hi)

theorem Matches.pad (h : Matches G x y t) (ht : 0 < t) (hp : 3 ≤ n) :
    Matches (Ear.graph G x y n) (.inl x) (.inl y) t := by
  intro Ω _ _ k d hn w
  constructor
  · intro hs
    have hg := ((test hn ht w).mp hs).1
    obtain ⟨F,hF,hb⟩ := (h _ k d hn w).mp hs
    obtain ⟨R,hR,hr⟩ := extend F hF (free hn hg (F x) (F y) (n := n+1) (by omega))
    exact ⟨R,hR,by rw [hr,hr]; exact hb⟩
  · rintro ⟨F,hF,hb⟩
    exact (h _ k d hn w).mpr ⟨fun x => F (.inl x),fun _ _ he =>
      hF ((Ear.includeOld G x y n).map_adj he),hb⟩

theorem fold_iff :
    HasFold G k n ↔ ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω),
      Fintype.card Ω = n ∧ ∃ T : V → State Ω k, Valid G apart T := by
  classical
  constructor
  · rintro ⟨Ω,fo,h,⟨f⟩⟩
    exact ⟨Ω,fo,inferInstance,h,fun x => ⟨f.colors x,f.size x⟩,fun _ _ e => f.separate e⟩
  rintro ⟨Ω,fo,_,h,F,hF⟩
  exact ⟨Ω,fo,h,⟨⟨fun x => (F x).val,fun x => (F x).property,fun _ _ e => hF e⟩⟩⟩

theorem two {a b : V} (he : G.Adj a b) (h : HasFold G k n) : 2*k ≤ n := by
  obtain ⟨Ω,_,_,hn,T,hT⟩ := fold_iff.mp h
  have h₁ := card_le_univ ((T a).val ∪ (T b).val)
  rw [card_union_of_disjoint (hT he),(T a).property,(T b).property] at h₁
  omega

theorem with_edge (F : V → State Ω k) (hF : Valid G apart F) (he : apart (F x) (F y)) :
    Valid (G ⊔ edge x y) apart F := by
  rintro i j (e|e)
  · exact hF e
  rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he
  · exact sym _ _ he

theorem Matches.exact (h : Matches G x y t) (ht : 0 < t) (he : x ≠ y)
    {a b : V} (ha : G.Adj a b) (k n : ℕ) :
    (HasFold G k n ↔ 8*k ≤ 3*n) ∧
    (HasFold (G ⊔ edge x y) k n ↔ num t*k ≤ den t*n) := by
  by_cases hn : 2*k ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro hf
      obtain ⟨Ω,_,_,hc,F,hF⟩ := fold_iff.mp hf
      exact (both hc ht).1.mp ((h _ k d hc false).mpr ⟨F,hF,by simp⟩)
    · intro hp
      have hc := Fintype.card_fin (2*k+d)
      obtain ⟨F,hF,_⟩ := (h _ k d hc false).mp ((both hc ht).1.mpr hp)
      exact fold_iff.mpr ⟨_,inferInstance,inferInstance,hc,F,hF⟩
    · intro hf
      obtain ⟨Ω,_,_,hc,F,hF⟩ := fold_iff.mp hf
      have hu := hF (x := x) (y := y) (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,he⟩))
      exact (both hc ht).2.mp ((h _ k d hc true).mpr
        ⟨F,fun _ _ e => hF (.inl e),fun _ => hu⟩)
    · intro hp
      have hc := Fintype.card_fin (2*k+d)
      obtain ⟨F,hF,hw⟩ := (h _ k d hc true).mp ((both hc ht).2.mpr hp)
      exact fold_iff.mpr ⟨_,inferInstance,inferInstance,hc,F,with_edge F hF (hw rfl)⟩
  have hl : ¬ HasFold G k n := fun f => hn (two ha f)
  have hr : ¬ HasFold (G ⊔ edge x y) k n := fun f =>
    hn (two (G := G ⊔ edge x y) (a := a) (b := b) (.inl ha) f)
  have hh : den t*n < num t*k := calc
    _ < den t*(2*k) := Nat.mul_lt_mul_of_pos_left (by omega) (den_pos t)
    _ = (2*den t)*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by have := determinant t; omega)
  exact ⟨iff_of_false hl (by omega),iff_of_false hr hh.not_ge⟩

end FracDenom.Halves
