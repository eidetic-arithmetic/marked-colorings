/-
Choose two subsets in each of four regions of an alphabet.
Their total intersection ranges over an integer interval.
-/
import FracDenom.HalfStep

open Finset
namespace FracDenom.Halves

variable {Ω : Type} [DecidableEq Ω] {a b n z x : ℕ}

def Allowed (n a b z : ℕ) := z ≤ min a b ∧ a+b-n ≤ z

theorem portion (S : Finset Ω) (h : Allowed S.card a b z) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.card = a ∧ B.card = b ∧ (A ∩ B).card = z := by
  unfold Allowed at h
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show a ≤ S.card by omega)
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (show z ≤ A.card by omega)
  have h₁ := card_sdiff_add_card_eq_card hA
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq (show b-z ≤ (S \ A).card by omega)
  have hd : Disjoint A V := disjoint_left.mpr fun _ he hf => (mem_sdiff.mp (hV hf)).2 he
  have he : A ∩ (U ∪ V) = U := by
    rw [inter_union_distrib_left,inter_eq_right.mpr hU,disjoint_iff_inter_eq_empty.mp hd,
      union_empty]
  exact ⟨A,hA,U ∪ V,union_subset (hU.trans hA) (hV.trans sdiff_subset),ha,
    by rw [card_union_of_disjoint (hd.mono_left hU)]; omega,by rw [he,hu]⟩

theorem can_meet [Fintype Ω] {k : ℕ} (hn : 2*k ≤ Fintype.card Ω) (hz : z ≤ k) :
    ∃ A B : Excess.State Ω k, meet A B = z := by
  obtain ⟨A,_,B,_,ha,hb,he⟩ := portion (univ : Finset Ω)
    (show Allowed _ k k z by unfold Allowed; rw [card_univ]; omega)
  exact ⟨⟨A,ha⟩,⟨B,hb⟩,he⟩

theorem split_interval {l u r v : ℕ} (h : l ≤ u) (g : r ≤ v)
    (hl : l+r ≤ x) (hu : x ≤ u+v) :
    ∃ y z, l ≤ y ∧ y ≤ u ∧ r ≤ z ∧ z ≤ v ∧ x = y+z := by
  refine ⟨min (x-r) u,x-min (x-r) u,?_⟩
  omega

theorem four {n m p q a b c d e f g h : ℕ}
    (h₁ : max a b ≤ n) (h₂ : max c d ≤ m) (h₃ : max e f ≤ p) (h₄ : max g h ≤ q)
    (hl : (a+b-n)+(c+d-m)+(e+f-p)+(g+h-q) ≤ x)
    (hu : x ≤ min a b + min c d + min e f + min g h) :
    ∃ i j k l, Allowed n a b i ∧ Allowed m c d j ∧ Allowed p e f k ∧ Allowed q g h l ∧
      x = i+j+k+l := by
  have t₁ : a+b-n ≤ min a b := by clear * - h₁; omega
  have t₂ : c+d-m ≤ min c d := by clear * - h₂; omega
  have t₃ : e+f-p ≤ min e f := by clear * - h₃; omega
  have t₄ : g+h-q ≤ min g h := by clear * - h₄; omega
  obtain ⟨y,l,hy,hy',hl',hl'',rfl⟩ := split_interval
    (Nat.add_le_add (Nat.add_le_add t₁ t₂) t₃) t₄ hl hu
  obtain ⟨w,k,hw,hw',hk,hk',rfl⟩ := split_interval (Nat.add_le_add t₁ t₂) t₃ hy hy'
  obtain ⟨i,j,hi,hi',hj,hj',rfl⟩ := split_interval t₁ t₂ hw hw'
  exact ⟨i,j,k,l,⟨hi',hi⟩,⟨hj',hj⟩,⟨hk',hk⟩,⟨hl'',hl'⟩,rfl⟩

variable {A B P Q R S C D : Finset Ω}

def pack (P Q R S : Finset Ω) := P ∪ Q ∪ R ∪ S

structure Parts (C D P Q R S : Finset Ω) : Prop where
  p : P ⊆ C ∩ D
  q : Q ⊆ C \ D
  r : R ⊆ D \ C
  s : ∀ o ∈ S, o ∉ C ∪ D

theorem Parts.tally (h : Parts C D P Q R S) :
    (pack P Q R S).card = P.card + Q.card + R.card + S.card ∧
    (pack P Q R S ∩ C).card = P.card + Q.card ∧
    (pack P Q R S ∩ D).card = P.card + R.card ∧
    (pack P Q R S ∩ (C ∩ D)).card = P.card := by
  obtain ⟨hp,hq,hr,hs⟩ := h
  have hPQ : Disjoint P Q := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (hq b)).2 (mem_inter.mp (hp a)).2
  have hPR : Disjoint P R := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (hr b)).2 (mem_inter.mp (hp a)).1
  have hQR : Disjoint Q R := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (hr b)).2 (mem_sdiff.mp (hq a)).1
  have hU : P ∪ Q ∪ R ⊆ C ∪ D :=
    union_subset (union_subset ((hp.trans inter_subset_left).trans subset_union_left)
      ((hq.trans sdiff_subset).trans subset_union_left))
      ((hr.trans sdiff_subset).trans subset_union_right)
  have hS : Disjoint (P ∪ Q ∪ R) S := disjoint_left.mpr fun _ a b => hs _ b (hU a)
  have eC : pack P Q R S ∩ C = P ∪ Q := by
    ext o
    specialize hs o
    have hp := @hp o
    have hq := @hq o
    have hr := @hr o
    simp only [pack,mem_inter,mem_sdiff,mem_union] at hp hq hr hs ⊢
    tauto
  have eD : pack P Q R S ∩ D = P ∪ R := by
    ext o
    specialize hs o
    have hp := @hp o
    have hq := @hq o
    have hr := @hr o
    simp only [pack,mem_inter,mem_sdiff,mem_union] at hp hq hr hs ⊢
    tauto
  have eI : pack P Q R S ∩ (C ∩ D) = P := by
    rw [← inter_assoc,eC,inter_comm,inter_union_distrib_left,
      inter_eq_right.mpr (hp.trans inter_subset_right),
      disjoint_iff_inter_eq_empty.mp (show Disjoint D Q from
        disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hq b)).2 a),union_empty]
  refine ⟨?_,by rw [eC,card_union_of_disjoint hPQ],by rw [eD,card_union_of_disjoint hPR],
    by rw [eI]⟩
  unfold pack
  rw [card_union_of_disjoint hS,card_union_of_disjoint (disjoint_union_left.mpr ⟨hPR,hQR⟩),
    card_union_of_disjoint hPQ]

theorem Parts.common {T U V W : Finset Ω} (h : Parts C D P Q R S) (g : Parts C D T U V W) :
    (pack P Q R S ∩ pack T U V W).card =
      (P ∩ T).card + (Q ∩ U).card + (R ∩ V).card + (S ∩ W).card := by
  have i : Parts C D (P ∩ T) (Q ∩ U) (R ∩ V) (S ∩ W) :=
    ⟨inter_subset_left.trans h.p,inter_subset_left.trans h.q,inter_subset_left.trans h.r,
     fun o ho => h.s o (mem_inter.mp ho).1⟩
  suffices pack P Q R S ∩ pack T U V W = pack (P ∩ T) (Q ∩ U) (R ∩ V) (S ∩ W) by
    rw [this]; exact i.tally.1
  ext o
  have hp := @h.p o
  have hq := @h.q o
  have hr := @h.r o
  have hs := h.s o
  have ht := @g.p o
  have hu := @g.q o
  have hv := @g.r o
  have hw := g.s o
  simp only [pack,mem_inter,mem_sdiff,mem_union] at hp hq hr hs ht hu hv hw ⊢
  by_cases hc : o ∈ C <;> by_cases hd : o ∈ D <;>
    simp_all only [not_true_eq_false,not_false_eq_true,and_false,and_true,
      or_false,or_true,false_or,imp_false]

end FracDenom.Halves
