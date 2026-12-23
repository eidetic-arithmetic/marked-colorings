/-
Select compatible outputs over arbitrary finite products.
The choices at the endpoints of each edge are independent.
-/
import FracDenom.WindowsDefault

open Finset
namespace FracDenom.Windows
open Palettes

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

variable {d e : W} {f : Row n → W}

def Representative (k : I → ℕ) (c : Row n → W) (d : W) :=
  ∃ a, ∀ X, Valid k X → Away a X → Typical c X d

theorem select [Fintype I] (l : Rule k c) (m : Wide n k) :
    ∃ d, Representative k c d := by
  by_cases he : ∃ a b, Persistent k c a b
  · obtain ⟨a,b,h⟩ := he
    obtain ⟨x,hx⟩ := h.centered l m
    choose U hu ha _ _ _ using fun i => (m i).choose (x i) (x i) (x i) (x i) (k i) le_rfl
    refine ⟨c U,x,fun X hX hxx => ⟨x,x,?_⟩⟩
    intro y z Y g _ hj
    exact hx.away l m (fun i => (Farey.changed (g i)).trans (hX i)) hu
      (fun i => by simp [(g i).entry,hj.flip i,hxx i]) ha
  push Not at he
  obtain ⟨d,t⟩ := uniform l m he
  let a : Letter n := fun i => ⟨0,by have := m.space i; omega⟩
  exact ⟨d,a,fun X hx _ => t X hx⟩

theorem Typical.read (m : Wide n k) (r : Typical c R d)
    (hr : Valid k R) (hs : Valid k S) (hd : ∀ i, Disjoint (R i) (S i)) :
    ∃ U, Valid k U ∧ (∀ i, Disjoint (U i) (S i)) ∧ c U = d := by
  obtain ⟨a,b,h⟩ := r
  choose x hx hxa _ using fun i => Farey.member (show 3 ≤ (R i).card by
    rw [hr]; have := (m i).depth; omega) (a i) (a i)
  choose y _ hy using fun i => exists_mem_notMem_of_card_lt_card
    (show (insert (b i) (R i ∪ S i)).card < (univ : Finset (Fin (n i))).card by
      rw [card_univ,Fintype.card_fin]
      have := m.space i
      have := card_insert_le (b i) (R i ∪ S i)
      have := card_union_le (R i) (S i)
      have := hr i
      have := hs i
      omega)
  have hj (i) : y i ≠ b i ∧ y i ∉ R i ∧ y i ∉ S i := by simpa using hy i
  obtain ⟨U,g⟩ := move (show In x R from hx) (show Away y R from fun i => (hj i).2.1)
  refine ⟨U,fun i => (Farey.changed (g i)).trans (hr i),fun i => disjoint_left.mpr ?_,
    h g hxa (fun i => (hj i).1)⟩
  intro u hX hs
  rcases ((g i).entry _).mp hX with rfl|hv
  · exact (hj i).2.2 hs
  exact disjoint_left.mp (hd i) hv.2 hs

theorem Representative.pair (u : Representative k c d) (v : Representative k f e)
    (m : Wide n k) : ∃ R S, Valid k R ∧ Valid k S ∧
      (∀ i, Disjoint (R i) (S i)) ∧ c R = d ∧ f S = e := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  choose R S hr hs hx hy hd using fun i => Farey.separate (m i) (a i) (b i)
  obtain ⟨X,hX,h₁,h₂⟩ := (ha R hr hx).read m hr hs hd
  obtain ⟨Y,hY,h₃,h₄⟩ := (hb S hs hy).read m hs hX (fun i => (h₁ i).symm)
  exact ⟨X,Y,hX,hY,fun i => (h₃ i).symm,h₂,h₄⟩

end FracDenom.Windows
