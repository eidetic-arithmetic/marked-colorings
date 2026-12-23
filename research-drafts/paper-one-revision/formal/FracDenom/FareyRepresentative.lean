/-
Two selected values can be read on disjoint k-sets. Each
side may exclude one center, and needs just one free exchange.
-/
import FracDenom.FareyDefault

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

variable [Fintype V] {d e : W} {f : Finset V → W}

def Representative (k : ℕ) (c : Finset V → W) (d : W) :=
  ∃ a : V, ∀ X : Finset V, X.card = k → a ∉ X → Typical c X d

theorem select (l : Rule k c) (m : Width k V) :
    ∃ d, Representative k c d := by
  have hp := m.spare
  by_cases he : ∃ a b, Persistent k c a b
  · obtain ⟨a,b,h⟩ := he
    obtain ⟨x,hx⟩ := h.centered l m
    obtain ⟨U,hu,ha,_⟩ := m.choose x x x x k le_rfl
    refine ⟨c U,x,fun X hX hxx => ⟨x,x,?_⟩⟩
    intro i j Y g _ hj
    exact hx.away l m ((changed g).trans hX) hu (by simp [g.entry,hj.symm,hxx]) ha
  push Not at he
  obtain ⟨d,t⟩ := uniform l m he
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact ⟨d,a,fun X hx _ => t X hx⟩

theorem separate (m : Width k V) (a b : V) :
    ∃ R S : Finset V, R.card = k ∧ S.card = k ∧ a ∉ R ∧ b ∉ S ∧ Disjoint R S := by
  obtain ⟨R,hr,ha,_⟩ := m.choose a a a a k le_rfl
  have he : k ≤ (insert b R)ᶜ.card := by
    rw [card_compl]; have := m.spare; have := card_insert_le b R; omega
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq he
  exact ⟨R,S,hr,hc,ha,fun e => mem_compl.mp (hs e) (mem_insert_self ..),
    disjoint_left.mpr (fun _ h r => mem_compl.mp (hs r) (mem_insert_of_mem h))⟩

theorem Typical.read (m : Width k V) (r : Typical c R d)
    (hr : R.card = k) (hs : S.card = k) (hd : Disjoint R S) :
    ∃ U : Finset V, U.card = k ∧ Disjoint U S ∧ c U = d := by
  obtain ⟨a,b,h⟩ := r
  obtain ⟨i,hi,hia,_⟩ := member (show 3 ≤ R.card by have := m.depth; omega) a a
  have hu : (insert b (R ∪ S)).card < (univ : Finset V).card := by
    rw [card_univ]
    have := m.spare
    have := card_insert_le b (R ∪ S)
    have := card_union_le R S
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hjb,hj,hjs⟩ : j ≠ b ∧ j ∉ R ∧ j ∉ S := by simpa using hj
  obtain ⟨U,g,he⟩ := change hi hj
  refine ⟨U,he.trans hr,disjoint_left.mpr ?_,h g hia hjb⟩
  intro u hX hy
  rcases (g.entry _).mp hX with rfl|hv
  · exact hjs hy
  exact disjoint_left.mp hd hv.2 hy

theorem Representative.pair (u : Representative k c d) (v : Representative k f e)
    (m : Width k V) : ∃ R S : Finset V,
      R.card = k ∧ S.card = k ∧ Disjoint R S ∧ c R = d ∧ f S = e := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  obtain ⟨R,S,hr,hs,hx,hy,hd⟩ := separate m a b
  obtain ⟨X,hX,h₁,h₂⟩ := (ha R hr hx).read m hr hs hd
  obtain ⟨Y,hY,h₃,h₄⟩ := (hb S hs hy).read m hs hX h₁.symm
  exact ⟨X,Y,hX,hY,h₃.symm,h₂,h₄⟩

end FracDenom.Farey
