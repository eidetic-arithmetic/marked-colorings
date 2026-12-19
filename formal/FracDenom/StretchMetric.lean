/-
A link of even parity counts changes of bit, and one of odd
parity counts coincidences. Two realizations of the same rule
give ordinary subdivisions and balanced cut systems.
-/
import FracDenom.StretchRoad

open SimpleGraph Finset
namespace FracDenom.Stretch
open Excess
open Ladder (Trip)

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k d n t P : ℕ}

def miss (n : ℕ) (A B : Finset Ω) :=
  if n%2 = 0 then Two.dist A B else Fintype.card Ω - Two.dist A B

theorem flip (A B : Finset Ω) (n : ℕ) :
    miss (n+1) A B = miss n Aᶜ B := by
  have h := Two.opposite B A
  rw [Two.comm B A,Two.comm B Aᶜ] at h
  unfold miss; split_ifs <;> omega

theorem step (A B : Finset Ω) : miss 1 A B = Two.dist Aᶜ B := flip A B 0

theorem destination (A B : Finset Ω) (n : ℕ) :
    miss n A B = Two.dist A (if n%2=0 then B else Bᶜ) := by
  have := Two.opposite A B
  unfold miss; split <;> omega

theorem scaled (ht : Odd t) (A B : Finset Ω) (n : ℕ) :
    miss (n*t) A B = miss n A B := by
  have ho : t%2 = 1 := Nat.odd_iff.mp ht
  simp [miss,Nat.mul_mod n t,ho]

theorem ordinary (hn : Fintype.card Ω = 2*k+d) (A B : State Ω k) :
    Trip apart n A B ↔ miss n A.val B.val ≤ n*d := by
  have hx := Two.distance A.val B.val
  have hy := Two.opposite A.val B.val
  have hz := card_sdiff_add_card_inter A.val B.val
  rw [A.property,B.property] at hx
  rw [A.property] at hz
  rw [criterion hn]
  have hm : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  unfold miss charge
  split
  · have hh : n*d = 2*(n/2*d) := by rw [← mul_assoc,show 2*(n/2)=n by omega]
    omega
  have hh : n*d = 2*(n/2*d)+d := by rw [← mul_assoc,← Nat.succ_mul,show (2*(n/2)).succ=n by omega]
  omega

theorem one_link (ht : Odd t) (hn : Fintype.card Ω = 2*k+d) (A B : State Ω k) :
    Trip (Trip apart t) n A B ↔ miss n A.val B.val ≤ n*(t*d) := by
  rw [flatten,ordinary hn,scaled ht,mul_assoc]

def near (P : ℕ) (A B : State Ω k) := miss 1 A.val B.val ≤ P

theorem near_sym (A B : State Ω k) : near P A B → near P B A := by
  simp only [near,miss,Two.comm A.val B.val]; exact id

theorem near_total (hn : Fintype.card Ω = 2*k) (A : State Ω k) : ∃ B, near P A B :=
  ⟨⟨A.valᶜ,by rw [card_compl,hn,A.property]; omega⟩,by simp [near,step]⟩

theorem halfway (he : Even P) (A B : Finset Ω) (ha : A.card = k) (hb : B.card = k)
    (h : Two.dist A B ≤ P+d) :
    ∃ C : Finset Ω, C.card = k ∧ Two.dist A C ≤ P ∧ Two.dist C B ≤ d := by
  obtain ⟨m,rfl⟩ := he
  let l := min m (B \ A).card
  have hs := card_sdiff_add_card_inter B A
  rw [inter_comm] at hs
  have ht := card_sdiff_add_card_inter A B
  obtain ⟨C,hc,h₁,h₂⟩ := Two.pick A B (u := (A ∩ B).card) (w := l)
    (v := (A \ B).card-l) (t := 0) le_rfl (Nat.sub_le ..) (min_le_right ..) (Nat.zero_le _)
  have hx := Two.distance A C
  have hy := Two.distance B C
  have hz := Two.distance A B
  rw [Two.comm B C] at hy
  unfold l at *
  exact ⟨C,by omega⟩

theorem balanced (he : Even P) (hn : Fintype.card Ω = 2*k) (A B : State Ω k) :
    Trip (near P) n A B ↔ miss n A.val B.val ≤ n*P := by
  induction n generalizing A with
  | zero =>
    simp only [miss,Nat.zero_mod,ite_true,zero_mul,Nat.le_zero]
    constructor
    · rintro ⟨f,hf,hg,_⟩
      rw [hf.symm.trans hg,Two.self]
    intro h
    have ha := Two.distance A.val B.val
    have h₁ := A.property
    have h₂ := B.property
    have h₃ := eq_of_subset_of_card_le (inter_subset_left (s₁ := A.val) (s₂ := B.val)) (by omega)
    have h₄ := eq_of_subset_of_card_le (inter_subset_right (s₁ := A.val) (s₂ := B.val)) (by omega)
    obtain rfl : A = B := Subtype.ext (h₃.symm.trans h₄)
    exact Trip.nil ..
  | succ n ih =>
    rw [flip,destination,Nat.succ_mul,add_comm (n*P)]
    constructor
    · rintro ⟨f,rfl,rfl,h⟩
      have h₁ := h 0 (by omega)
      rw [near,step] at h₁
      have h₂ := (ih (f 1)).mp ⟨fun i => f (i+1),rfl,rfl,fun i h' => h _ (by omega)⟩
      rw [destination] at h₂
      exact (Two.triangle ..).trans (Nat.add_le_add h₁ h₂)
    intro h
    obtain ⟨C,hc,h₁,h₂⟩ := halfway he A.valᶜ (if n%2=0 then B.val else B.valᶜ) (k := k)
      (by rw [card_compl,hn,A.property]; omega)
      (by split
          · exact B.property
          · rw [card_compl,hn,B.property]; omega) h
    apply Trip.cons (y := ⟨C,hc⟩) (by rw [near,step]; exact h₁)
    rw [ih,destination]; exact h₂

end FracDenom.Stretch
