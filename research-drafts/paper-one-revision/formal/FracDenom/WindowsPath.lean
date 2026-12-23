/-
Products of context graphs are connected by simultaneous
exchanges. Use two moves, with a common neighbor in each
coordinate, to make a change in a single coordinate.
-/
import FracDenom.WindowsBasic

open Finset
namespace FracDenom.Windows
open Palettes

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

def Room (n k : I → ℕ) := ∀ i, 4 ≤ k i ∧ k i+5 ≤ n i

theorem Wide.room (m : Wide n k) : Room n k :=
  fun i => ⟨(m i).depth,by have := (m i).depth; have := m.space i; omega⟩

theorem Wide.more (m : Wide n k) : Room n (fun i => k i+1) := by
  intro i
  dsimp only
  have := (m i).depth
  have := m.space i
  exact ⟨by omega,by omega⟩

theorem middle {p d : ℕ} (hd : 4 ≤ d) (hp : d+5 ≤ p) {a b : Fin p}
    {U X : Finset (Fin p)} (h : Farey.Context d a b U) (e : U = X ∨ Farey.Nearby U X) :
    ∃ Y, Farey.Context d a b Y ∧ Farey.Nearby U Y ∧ Farey.Nearby X Y := by
  have hh := h.size
  have many : U.card+4 < Fintype.card (Fin p) := by rw [Fintype.card_fin]; omega
  rcases e with rfl|⟨x,y,f⟩
  · obtain ⟨x,hx,_⟩ := Farey.member (show 3 ≤ U.card by omega) a b
    obtain ⟨z,hz,za,zb,_⟩ := Farey.fresh many a b a b
    obtain ⟨Y,g,_⟩ := change hx hz
    exact ⟨Y,h.step g za zb,⟨_,_,g⟩,⟨_,_,g⟩⟩
  obtain ⟨z,hz,za,zb,zy,_⟩ := Farey.fresh many a b y y
  obtain ⟨Y,g,_⟩ := change f.old hz
  exact ⟨Y,h.step g za zb,⟨_,_,g⟩,⟨_,_,Farey.fork f g zy.symm⟩⟩

theorem bridge (m : Room n k) (h : Ctx k a b R)
    (e : ∀ i, R i = S i ∨ Farey.Nearby (R i) (S i)) :
    ∃ T, Ctx k a b T ∧ Near R T ∧ Near S T := by
  choose T ht hn he using fun i => middle (m i).1 (m i).2 (h i) (e i)
  exact ⟨T,ht,hn,he⟩

theorem path [Fintype I] {P : Row n → Prop} (m : Room n k) (r : Ctx k a b R) (p : P R)
    (next : ∀ ⦃X Y⦄, Ctx k a b X → Ctx k a b Y → Near X Y → P X → P Y)
    (t : Ctx k a b T) : P T := by
  classical
  let dist (X : Row n) := ∑ i, (X i \ T i).card
  suffices ∀ d : ℕ, ∀ U, Ctx k a b U → P U → dist U = d → P T from this _ R r p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U u hu hd
    by_cases he : ∀ i, U i = T i
    · exact funext he ▸ hu
    push Not at he
    obtain ⟨i,hi⟩ := he
    obtain ⟨x,y,S,e,hs,hl,_,he⟩ := closer (show (U i).card = (T i).card by
      have := (u i).size; have := (t i).size; omega) hi
    let X := Function.update U i S
    have hx : Ctx k a b X := by
      intro j
      by_cases hj : j = i
      · subst j; rw [show X i = S from Function.update_self ..]
        exact ⟨by rw [hs,(u i).size],fun h => (mem_union.mp (he h)).elim (u i).left (t i).left,
          fun h => (mem_union.mp (he h)).elim (u i).right (t i).right⟩
      simpa [X,hj] using u j
    have hn (j) : U j = X j ∨ Farey.Nearby (U j) (X j) := by
      by_cases hj : j = i
      · subst j; rw [show X i = S from Function.update_self ..]; exact Or.inr ⟨_,_,e⟩
      exact Or.inl (Function.update_of_ne hj ..).symm
    obtain ⟨Y,hy,f,g⟩ := bridge m u hn
    have hv : dist X < dist U := by
      apply sum_lt_sum _ ⟨i,mem_univ _,by simpa [X] using hl⟩
      intro j _
      by_cases hj : j = i
      · subst j; simpa [X] using hl.le
      simp [X,hj]
    exact ih _ (hv.trans_eq hd) X hx (next hy hx g.flip (next u hy f hu)) rfl

end FracDenom.Windows
