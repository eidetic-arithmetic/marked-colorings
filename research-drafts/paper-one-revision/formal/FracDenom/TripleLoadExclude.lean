/-
A letter degree excludes the ninth letter, double demand, and the eighth letter with a surplus.
-/
import FracDenom.TripleLoadCongruence

open Finset
namespace FracDenom.TripleLoad

open Triples OpenPaths
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}


theorem one_extra (a : ∑ x ∈ W, d x = 1) :
    ∃ x ∈ W, d x = 1 ∧ ∀ y ∈ W, y ≠ x → d y = 0 := by
  obtain ⟨x,h,l⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ W, d x ≠ 0 by omega)
  rw [← add_sum_erase _ _ h] at a
  refine ⟨x,h,by omega,?_⟩
  intro y k n
  have := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨n,k⟩ : y ∈ W.erase x)
  omega

theorem Load.extra_point (_p : Load W M F d) (k : e ∈ tri W) (l : x ∈ e) :
    extra M F d e ≤ surplus W M F d x :=
  single_le_sum (f:=extra M F d) (fun _ _ => Nat.zero_le _)
    (at_iff.mpr ⟨k,l⟩ : e ∈ atLetter (tri W) x)

theorem Load.no_double (p : Load W M F d) (w : W.card = 7) (a : ∑ x ∈ W, d x = 2) : False := by
  have q : M.card = 5 := by have := p.sizes.1; omega
  have l := p.cap
  norm_num [w,a,q,Nat.choose] at l
  have h : High W M F := by
    apply p.all_top
    intro i k
    have := p.floor k
    norm_num [w,a,q,Nat.choose] at this ⊢
    omega
  obtain ⟨z,k,j⟩ := ordinary (S:=W) Subset.rfl (show ∑ x ∈ W, d x < W.card by omega)
  obtain ⟨t,g⟩ := h.multiple p.wide k
  have s := p.point k
  have := surplus_le W M F d z
  norm_num [w,a,q,j,Nat.choose] at s g
  omega

theorem Load.no_nine (p : Load W M F d) (w : W.card = 9) (a : ∑ x ∈ W, d x = 1) : False := by
  have q : M.card = 6 := by have := p.sizes.1; omega
  have l := p.cap
  norm_num [w,a,q,Nat.choose] at l
  have h : High W M F := by
    intro i k
    have := p.floor k
    norm_num [w,a,q,Nat.choose] at this
    rcases (p.full i k).classify p.wide with t|t|t|t
    · exact t
    · have := t.total; omega
    · have := t.total; omega
    omega
  obtain ⟨z,k,j⟩ := ordinary (S:=W) Subset.rfl (show ∑ x ∈ W, d x < W.card by omega)
  obtain ⟨t,g⟩ := h.multiple p.wide k
  have s := p.point k
  have := surplus_le W M F d z
  norm_num [w,a,q,j,Nat.choose] at s g
  omega

theorem Load.no_eight (p : Load W M F d) (w : W.card = 8) (a : ∑ x ∈ W, d x = 1) : False := by
  have q : M.card = 5 := by have := p.sizes.1; omega
  have l := p.cap
  norm_num [w,a,q,Nat.choose] at l
  have t (i) (k : i ∈ M) : Top W (F i) ∨ Middle W (F i) := by
    have := p.floor k
    norm_num [w,a,q,Nat.choose] at this
    rcases (p.full i k).classify p.wide with r|r|r|r
    · exact .inl r
    · exact .inr r
    · have := r.total; omega
    omega
  have h : High W M F := by
    intro i k
    rcases t i k with b|b
    · exact b
    have v := b.total
    have r := p.floor k
    norm_num [w,a,q,Nat.choose] at r v
    have o : High W (M.erase i) F := by
      intro j y
      rcases t j (mem_erase.mp y).2 with u|u
      · exact u
      have := u.total
      have f := p.below k y
      norm_num [w,a,q,Nat.choose] at f
      omega
    obtain ⟨S,m,n,u,_⟩ := b.rare
    obtain ⟨z,z',j⟩ := ordinary m (show ∑ x ∈ W, d x < S.card by omega)
    obtain ⟨_,g⟩ := o.one p.wide k (m z')
    have s := p.point (m z')
    have := surplus_le W M F d z
    norm_num [w,a,q,j,u _ z',Nat.choose] at s g
    omega
  have y := h.excess p
  norm_num [w,a,q,Nat.choose] at y
  have n : slack W M F d = 0 := by
    refine sum_eq_zero fun e he => ?_
    obtain ⟨z,k,j⟩ := ordinary (down he) (show ∑ x ∈ W, d x < e.card by rw [a,size he]; decide)
    obtain ⟨_,g⟩ := h.multiple p.wide (down he k)
    have s := p.point (down he k)
    have := surplus_le W M F d z
    have := p.extra_point he k
    norm_num [w,a,q,j,Nat.choose] at s g
    omega
  omega

theorem Load.options (p : Load W M F d) :
    (∑ x ∈ W, d x) = 0 ∧ W.card ≤ 8 ∨ (∑ x ∈ W, d x) = 1 ∧ W.card = 7 := by
  rcases p.sizes.2 with r|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨r,(p.zero r).small⟩
  · have := p.wide
    exact .inr ⟨a,by
      have n : W.card ≠ 8 := fun k => p.no_eight k a
      have m : W.card ≠ 9 := fun k => p.no_nine k a
      omega⟩
  exact (p.no_double b a).elim

end FracDenom.TripleLoad
