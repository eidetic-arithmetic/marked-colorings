/-
A crossing cell in every row excludes all repetitions of the star names.
-/
import FracDenom.EdgeGridShield

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}
variable [Fintype Ω] {F : I → Finset V → Finset Ω}
variable {α β : ℕ} {l : Ω → Option (V ⊕ I)}
variable {E : I → Finset V} {j k : I}

noncomputable def ordinary (P : V → ℕ) := univ \ zeros P

omit [Fintype I] [Fintype Ω] in
@[simp] theorem ordinary_mem : y ∈ ordinary P ↔ y ∉ zeros P := by simp [ordinary]

omit [Fintype I] [Fintype Ω] in
theorem ordinary_sep (P : V → ℕ) : Disjoint (zeros P) (ordinary P) :=
  disjoint_left.mpr fun _ h k => ordinary_mem.mp k h

theorem Reduced.many (p : Reduced t F l α β h P R M T) (m : Matching E)
    (z : (zeros P).card ≤ 3) : Miss E (ordinary P) := by
  apply m.miss
  rw [ordinary,card_sdiff_of_subset (subset_univ _),card_univ]
  have := p.cover.alphabet
  omega

theorem Reduced.seal (p : Reduced t F l α β h P R M T) (m : Matching E)
    (g : Miss E (zeros P)) (z : (zeros P).card ≤ 3)
    (a : ∀ x y, Across P x y → ∀ r o,
      l o = some (.inl x) ∨ l o = some (.inl y) ∨ l o = some (.inr r) → o ∈ F r {x,y})
    (f : ∀ o ∈ M, ∀ j k, Shield F E o j → Shield F E o k → j = k) :
    Sealed F E := by
  intro o j k u v
  have b := p.many m z
  have d := p.array.size
  cases w : l o with
  | none => exact f o (by rw [← p.no]; exact mem_tags.mpr w) j k u v
  | some x =>
    cases x with
    | inl x =>
      by_cases l : x ∈ zeros P
      · have q := ordinary_mem.not.mpr (not_not.mpr l)
        have c (y) (hy : y ∈ ordinary P) (r) :=
          a x y ⟨l,ordinary_mem.mp hy⟩ r o (.inl w)
        exact m.only (u.letter d b q c) (v.letter d b q c)
      have c (y) (hy : y ∈ zeros P) (r) : o ∈ F r {x,y} := by
        rw [pair_comm]
        exact a y x ⟨hy,l⟩ r o (.inr (.inl w))
      exact m.only (u.letter d g l c) (v.letter d g l c)
    | inr r =>
      have c (x) (hx : x ∈ zeros P) (y) (hy : y ∈ ordinary P) :=
        a x y ⟨hx,ordinary_mem.mp hy⟩ r o (.inr (.inr w))
      exact (u.row g b (ordinary_sep P) c).trans (v.row g b (ordinary_sep P) c).symm

theorem Reduced.one_sealed (p : Reduced t F l α β 1 P R M T)
    (q : One P R M T) (m : Matching E) : Sealed F E := by
  refine p.seal m (m.miss q.three.ge) q.three.le
    (fun _ _ g _ _ h => p.one_cross q g h) ?_
  intro o ho j k u v
  have c (r) (e) (he : e ∈ pairs (zeros P)) : o ∈ F r e := by
    rw [← q.triangle o ho r,p.support] at he
    exact (mem_trace.mp he).2
  have w := union_subset (u.triangle p.array.size m q.three c) (v.triangle p.array.size m q.three c)
  by_contra n
  have := card_le_card w
  rw [card_union_of_disjoint (m.apart n),m.card,m.card,q.three] at this
  omega

theorem Reduced.twins_sealed (p : Reduced t F l α β 2 P R M T)
    (q : Twins P R M T a b i) (m : Matching E) (n : Separate E a b) : Sealed F E := by
  have z : (zeros P).card ≤ 3 := by rw [q.zero,card_pair q.ne]; decide
  have g := n.miss (Z:=zeros P) (by simp [q.zero]) (by simp [q.zero])
  refine p.seal m g z (fun _ _ w _ _ h => p.twins_cross q w (by tauto)) ?_
  intro o ho j k u v
  have c (x) (hx : x ∈ zeros P) (y) (hy : y ∈ ordinary P) :=
    p.twins_cross (r:=i o) (o:=o) q ⟨hx,ordinary_mem.mp hy⟩
      (.inr (.inr (.inr (mem_filter.mpr ⟨ho,rfl⟩))))
  have b := p.many m z
  exact (u.row g b (ordinary_sep P) c).trans (v.row g b (ordinary_sep P) c).symm

end FracDenom.EdgeGrid
