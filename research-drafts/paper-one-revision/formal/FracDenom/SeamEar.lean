/-
A path along an existing edge adds bags of size three.
-/
import FracDenom.SeamBags

open SimpleGraph Finset
namespace FracDenom.Seam

variable {V : Type} {G : SimpleGraph V} {a b : V} {n t : ℕ}

theorem ear_width (h : TreewidthLE G t) (he : G.Adj a b) (ht : 2 ≤ t) (n : ℕ) :
    TreewidthLE (Ear.graph G a b n) t := by
  classical
  obtain ⟨A,ha,hs⟩ := Bags.lift h (old V n)
  let r := Ear.row a b n
  have next (m : ℕ) (hm : m ≤ n) :
      ∃ D : Bags (Ear.Vertex V n) t, A.Keeps D ∧ D.Holds (r m) (.inl b) ∧
      (∀ i < m, D.Holds (r i) (r (i+1))) ∧
      ∀ i (j : Fin n), Sum.inr j ∈ D.bag i → j.val < m := by
    induction m with
    | zero =>
      refine ⟨A,fun _ _ p => p,?_,fun i hi => by omega,?_⟩
      · rw [show r 0 = .inl a from Ear.start]
        exact ha (.inr he)
      intro i j hj
      obtain ⟨x,hx⟩ := hs _ _ hj
      simp at hx
    | succ m ih =>
      obtain ⟨D,hk,⟨i,hi,hj⟩,hd,hf⟩ := ih (by omega)
      let S : Finset (Ear.Vertex V n) := {r m,r (m+1),.inl b}
      have hc : S.card ≤ t+1 := (card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (by simp; omega)))
      have hu : r (m+1) = Sum.inr (⟨m,hm⟩ : Fin n) := Ear.at_new (⟨m,hm⟩ : Fin n)
      have had : ∀ x ∈ S, ∀ j, x ∈ D.bag j → x ∈ D.bag i := by
        intro x hx j h'
        simp only [S,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        · exact hi
        · rw [hu] at h'
          exact (Nat.lt_irrefl _ (hf _ _ h')).elim
        exact hj
      obtain ⟨E,hE,⟨p,hp⟩,_,herr⟩ := D.grow _ S hc had
      refine ⟨E,hk.trans hE,⟨p,by simp [hp,S]⟩,?_,?_⟩
      · intro j h'
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ h') with h'|rfl
        · exact hE (hd _ h')
        exact ⟨p,by simp [hp,S]⟩
      intro j z hz
      rcases herr j with e|⟨l,e⟩
      · rw [e] at hz
        simp only [S,mem_insert,mem_singleton] at hz
        rcases hz with h'|h'|h'
        · have := Ear.new_row (a := a) (b := b) h'.symm
          omega
        · have := Ear.new_row (a := a) (b := b) h'.symm
          omega
        contradiction
      exact Nat.lt_succ_of_lt (hf l _ (e ▸ hz))
  obtain ⟨D,hk,hb,hd,_⟩ := next n le_rfl
  have path (i : ℕ) (hi : i ≤ n) : D.Holds (r i) (r (i+1)) := by
    rcases lt_or_eq_of_le hi with h|h
    · exact hd _ h
    rw [h,show r (n+1) = .inl b from Ear.finish]
    exact hb
  apply Bags.Covers.width (D := D)
  rintro x y (rfl|e)
  · cases x with
    | inl x => exact hk (ha (x := x) (.inl rfl))
    | inr i =>
      obtain ⟨j,_,hj⟩ := hd i i.isLt
      rw [show r (i.val+1) = Sum.inr i from Ear.at_new i] at hj
      exact ⟨j,hj,hj⟩
  rcases Ear.kinds e with ⟨_,_,g,rfl,rfl⟩|⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hk (ha (.inr g))
  · exact path i hi
  obtain ⟨j,hj,hj'⟩ := path i hi
  exact ⟨j,hj',hj⟩

end FracDenom.Seam
