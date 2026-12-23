/-
The two excess triples are disjoint and avoid the distinguished letter.
-/
import FracDenom.TripleLoadSeven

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


theorem Seven.slack (p : Seven W M F d) : TripleLoad.slack W M F d = 2 := by
  have q := p.all.excess p.toLoad
  norm_num [p.letters,p.more,p.four,Nat.choose] at q
  omega

theorem Seven.surplus (p : Seven W M F d) (k : x ∈ W) :
    TripleLoad.surplus W M F d x + d x = 1 := by
  have a := p.degree k
  have b := surplus_le W M F d x
  rw [p.slack] at b
  obtain ⟨_,g⟩ := p.all.multiple p.wide k
  rw [p.letters,p.four] at g
  have := (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) k).trans p.more.le
  omega

theorem Seven.limit (p : Seven W M F d) (k : e ∈ tri W) : extra M F d e ≤ 1 := by
  obtain ⟨z,g⟩ := card_pos.mp (by rw [size k]; decide : 0 < e.card)
  have := p.extra_point k g
  have := p.surplus (down k g)
  omega

theorem Seven.two (p : Seven W M F d) :
    ((tri W).filter (fun e => extra M F d e = 1)).card = 2 := by
  have g (e) (i : e ∈ tri W) :
      extra M F d e = if extra M F d e = 1 then 1 else 0 := by
    have := p.limit i
    split <;> omega
  have h := p.slack
  unfold TripleLoad.slack at h
  rwa [sum_congr rfl g,← sum_filter,sum_const,smul_eq_mul,mul_one] at h

structure Twin (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    (x : V) (S T : Finset V) : Prop extends Seven W M F d where
  mark : x ∈ W
  single : d x = 1
  zero : ∀ z ∈ W, z ≠ x → d z = 0
  left : S ∈ tri W
  right : T ∈ tri W
  sep : Disjoint S T
  out : x ∉ S
  outside : x ∉ T
  plus : ∀ ⦃e⦄, e ∈ tri W → (extra M F d e = 1 ↔ e = S ∨ e = T)

theorem Seven.pair (p : Seven W M F d) : ∃ x S T, Twin W M F d x S T := by
  obtain ⟨x,h,u,v⟩ := one_extra p.more
  obtain ⟨S,T,n,b⟩ := card_eq_two.mp p.two
  obtain ⟨s,i⟩ := mem_filter.mp (show S ∈ (tri W).filter (fun e => extra M F d e = 1)
    by simp [b])
  obtain ⟨t,j⟩ := mem_filter.mp (show T ∈ (tri W).filter (fun e => extra M F d e = 1)
    by simp [b])
  have w := p.surplus h
  refine ⟨x,S,T,p,h,u,v,s,t,?_,?_,?_,?_⟩
  · refine disjoint_left.mpr fun z a c => ?_
    have r : {S,T} ⊆ atLetter (tri W) z :=
      insert_subset (at_iff.mpr ⟨s,a⟩) (singleton_subset_iff.mpr (at_iff.mpr ⟨t,c⟩))
    have k := sum_le_sum_of_subset (f:=extra M F d) r
    rw [sum_pair n,i,j] at k
    have l := p.surplus (down s a)
    unfold TripleLoad.surplus at l
    omega
  · intro f; have := p.extra_point s f; omega
  · intro f; have := p.extra_point t f; omega
  intro e k
  have g := congrArg (fun A => e ∈ A) b
  simpa only [mem_filter,k,true_and,mem_insert,mem_singleton,eq_iff_iff] using g

theorem Twin.swap (p : Twin W M F d x S T) : Twin W M F d x T S :=
  ⟨p.toSeven,p.mark,p.single,p.zero,p.right,p.left,p.sep.symm,p.outside,p.out,
    fun _ h => (p.plus h).trans or_comm⟩

theorem Twin.union (p : Twin W M F d x S T) : W = insert x (S ∪ T) :=
  (eq_of_subset_of_card_le (insert_subset p.mark (union_subset (down p.left) (down p.right)))
    (by rw [card_insert_of_notMem (by simp [p.out,p.outside]),card_union_of_disjoint p.sep,
      size p.left,size p.right,p.letters])).symm

end FracDenom.TripleLoad
