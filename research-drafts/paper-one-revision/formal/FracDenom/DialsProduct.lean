/-
The second address space expands one count r times and appends
the low digit. In particular the result can fill all positions.
-/
import FracDenom.DialsFront

open Finset
namespace FracDenom.Dials
open Branch Radix

variable {A : Type} {n s c t : ℕ}

abbrev Pair (A : Type) := Pad A ⊕ Pad A

def source : Test (Pair A) := pull Sum.inl (mark 3)

def out : Test (Pair A) := pull Sum.inr (fun a => mark 0 a ∨ mark 1 a)

theorem source_small : Local 1 (source : Test (Pair A)) := (mark_small 3).pull Sum.inl

theorem out_small : Local 2 (out : Test (Pair A)) :=
  ((mark_small 0).or (mark_small 1)).pull Sum.inr

variable (G : Grid A n)

def repeatCell (c : ℕ) (i : Place n) : Rule (Pair A) := fun _ σ =>
  G.counts (restrictTo Sum.inr σ) (mark 0) i = tally (restrictTo Sum.inl σ) (high G c)

def multiply (c : ℕ) : Rule (Pair A) := fun s σ =>
  first G c s (restrictTo Sum.inl σ) ∧ loaded G s (restrictTo Sum.inr σ) ∧
  (∀ i, repeatCell G c i s σ) ∧
  tally (restrictTo Sum.inr σ) (mark 1) = tally (restrictTo Sum.inl σ) (low G c)

def mulCost (m n : ℕ) :=
  firstCost m n + (loadCost m + ((n+1)*(2*budget 6) + 2*budget 6))

theorem compile_mul [Fintype A] (c : ℕ) :
    Compiles 6 (mulCost (Fintype.card A) n) (multiply G c) := by
  have hp (i : Place n) : Compiles 6 (2*budget 6) (repeatCell G c i) :=
    (((cell_small G 0 i).small (by decide : 3 ≤ 6)).pull Sum.inr).equal
      (((high_small G c).small (by decide)).pull Sum.inl)
  have hh := Compiles.group (Q := repeatCell G c) hp
  simp only [Place,Fintype.card_fin] at hh
  exact ((compile_first G c).pull Sum.inl).both (((compile_load G).pull Sum.inr).both
    (hh.both ((((mark_small 1).small (by decide : 1 ≤ 6)).pull Sum.inr).equal
      (((low_small G c).small (by decide)).pull Sum.inl))))

variable {G}

theorem multiply_counts {σ : Fin s → Pair A → Bool}
    (h : multiply G c s σ) (hc : c < (n+1)^(n+2)) :
    tally σ out = c*tally σ source := by
  obtain ⟨a,b,d,e⟩ := h
  have he : G.counts (restrictTo Sum.inr σ) (mark 0) =
      fun _ => tally (restrictTo Sum.inl σ) (high G c) := funext d
  unfold out
  rw [tally_pull,tally_or _ _ _ (fun j => (b.2 j).ne (by decide)),
    ← Grid.split_sum b.1 (mark 0),he,e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact first_counts a hc

theorem fill_mul (G : Grid A n) (hn : 3 ≤ n) (hc : c < (n+1)^(n+2))
    (hs : c*t ≤ s) (ht : (n+1)^2*t ≤ s) :
    ∃ σ, multiply G c s σ ∧ tally σ source = t := by
  obtain ⟨σ,hσ,hu⟩ := fill_first G hn hc hs ht
  have he := first_counts hσ hc
  rw [hu] at he
  obtain ⟨τ,hτ,hx,hy,-,-⟩ := four G (s := s) (fun _ => tally σ (high G c))
      (pile n (tally σ (low G c))) (fun _ => 0) (fun _ => 0) (by
        simp only [pile_total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero,he,hs])
  refine ⟨fun j => Sum.elim (σ j) (τ j),⟨hσ,hτ,fun i => congrFun hx i,?_⟩,hu⟩
  change tally τ (mark 1) = tally σ (low G c)
  rw [← Grid.split_sum hτ.1,hy,pile_total]

end FracDenom.Dials
