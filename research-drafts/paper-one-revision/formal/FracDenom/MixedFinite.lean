/-
Any submonoid of a finitely generated commutative monoid
containing a common positive multiple of the ambient monoid is
finitely generated. Pull back to coefficients and keep the
minimal quotients in each residue class.
-/
import FracDenom.FullUniform

open Finset
namespace FracDenom.Mixed

variable {I X : Type} [Fintype I] [AddCommMonoid X]

theorem residues (H : AddSubmonoid X) (a : I → X) {d : ℕ} (hd : 0 < d)
    (e : ∀ i, d • a i ∈ H) (h : ∀ x ∈ H, ∃ n : I → ℕ, ∑ i, n i • a i = x) : H.FG := by
  classical
  let b (i : I) := d • a i
  let v (r : I → Fin d) (q : I → ℕ) := ∑ i, ((r i).val + q i*d) • a i
  let S (r : I → Fin d) : Set (I → ℕ) :=
    {q | v r q ∈ H ∧ ∀ y, v r y ∈ H → y ≤ q → y = q}
  have hs (r) : (S r).Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    exact fun x hx y hy hxy hle => hxy (hy.2 x hx.1 hle)
  let T : Set X := Set.range b ∪ ⋃ r, v r '' S r
  rw [AddSubmonoid.fg_iff]
  refine ⟨T, le_antisymm (AddSubmonoid.closure_le.mpr ?_) ?_,
    (Set.finite_range b).union (Set.finite_iUnion fun r => (hs r).image (v r))⟩
  · rintro x (⟨i,rfl⟩ | hx)
    · exact e i
    obtain ⟨r,q,hq,rfl⟩ := Set.mem_iUnion.mp hx
    exact hq.1
  intro x hx
  obtain ⟨n,rfl⟩ := h x hx
  let r (i : I) : Fin d := ⟨n i % d, Nat.mod_lt _ hd⟩
  let q (i : I) := n i / d
  have eq : (∑ i, n i • a i) = v r q := by
    apply sum_congr rfl
    intro i _
    simp only [r,q,mul_comm (n i / d),Nat.mod_add_div]
  rw [eq] at hx ⊢
  let U : Set (I → ℕ) := {y | v r y ∈ H ∧ y ≤ q}
  obtain ⟨y,hy,hm⟩ := (wellFounded_lt (α := I → ℕ)).has_min U ⟨q,hx,le_rfl⟩
  have hmin : y ∈ S r := by
    refine ⟨hy.1,fun z hz hzy => ?_⟩
    by_contra hne
    exact hm z ⟨hz,hzy.trans hy.2⟩ (lt_of_le_of_ne hzy hne)
  have decomp : v r q = v r y + ∑ i, (q i - y i) • b i := by
    unfold v
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold b
    rw [← mul_smul,← add_smul,add_assoc,← add_mul,Nat.add_sub_of_le (hy.2 i)]
  rw [decomp]
  exact AddSubmonoid.add_mem _
    (AddSubmonoid.subset_closure (.inr (Set.mem_iUnion.mpr ⟨r,y,hmin,rfl⟩)))
    (AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure (s := T) (a := b i) (Or.inl ⟨i,rfl⟩)) _)

open Tables

theorem automatic [DecidableEq I] {p k : ℕ} {H : AddSubmonoid (Record I)}
    (hv : ∀ z ∈ H, Valid p k z) (h : Directions p k H) : H.FG := by
  classical
  obtain ⟨F,hF,hs⟩ := checklist p k I
  obtain ⟨d,hd,he⟩ := dilation.mp h
  refine residues H (fun i : F => i.val) hd (fun i => he _ (hF _ i.property)) ?_
  intro z hz
  obtain ⟨n,_,hn⟩ := AddSubmonoid.mem_closure_finset.mp (hs _ (hv z hz))
  exact ⟨fun i => n i.val,(Finset.sum_attach F (fun i => n i • i)).trans hn⟩

end FracDenom.Mixed
