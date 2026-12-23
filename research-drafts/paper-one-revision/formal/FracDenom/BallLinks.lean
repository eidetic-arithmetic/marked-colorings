/-
Every extra edge can be assigned to its unordered pair of centers.
-/
import FracDenom.BallRoutes

open SimpleGraph
namespace FracDenom.Balls

variable {V I : Type} {G : SimpleGraph V} {g t : ℕ}

def links (G : SimpleGraph V) (S : Set (Sym2 V)) (t : ℕ) (a : I → V) :=
  {e | ∃ i j, Link G S t (a i) (a j) e}

theorem count [Fintype V] [Fintype I] (hg : (g:ℕ∞) ≤ G.egirth)
    (ht : 2*t < g) (hw : 4*t < g ∨ Fintype.card I ≤ 1)
    (S : Set (Sym2 V)) (a : I → V) :
    (links G S t a).ncard ≤ (Fintype.card I).choose 2 := by
  classical
  let U := links G S t a
  have he (e : U) : ∃ i j, Link G S t (a i) (a j) e.val := e.property
  choose i j h using he
  have hn (e : U) : i e ≠ j e := fun z => (h e).ne hg ht (congrArg a z)
  let f (e : U) : (⊤ : SimpleGraph I).edgeSet := ⟨s(i e,j e),hn e⟩
  have hf : Function.Injective f := by
    intro e u hu
    have hu' := Sym2.eq_iff.mp (show s(i e,j e) = s(i u,j u) from congrArg Subtype.val hu)
    have h4 : 4*t < g := hw.resolve_right fun hh =>
      hn e (Fintype.card_le_one_iff.mp hh _ _)
    apply Subtype.ext
    apply (h e).unique _ hg h4
    rcases hu' with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
    · exact h u
    exact (h u).symm
  have hh := Fintype.card_le_of_injective f hf
  rw [← edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,
    Set.fintypeCard_eq_ncard] at hh
  exact hh

end FracDenom.Balls
