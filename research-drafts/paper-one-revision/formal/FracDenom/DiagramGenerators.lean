/-
Use one finite family of generators for the entire diagram.
The allowed settings of an individual copy form a principal ideal.
-/
import FracDenom.RoundMonoid

open Finset
namespace FracDenom.Diagram

abbrev Data (m : ℕ) := ℕ × (Fin m → ℕ)
abbrev Family (J : Type) (m : ℕ) := Finset J → AddSubmonoid (Data m)

variable {J R : Type} {m : ℕ}

structure Regular (M : Family J m) : Prop where
  decreasing : Antitone M
  admissible : ∀ T, ∀ p ∈ M T, ∀ i, p.2 i ≤ p.1
  finite : ∀ T, (M T).FG

structure ListOf (M : Family J m) (R : Type) [Fintype R] where
  gen : R → Data m
  label : R → Finset J
  positive : ∀ r, 0 < (gen r).1
  bounded : ∀ r i, (gen r).2 i ≤ (gen r).1
  member : ∀ r, gen r ∈ M (label r)
  span : ∀ T p, p ∈ M T ↔ ∃ n : R → ℕ,
    (∀ r, n r ≠ 0 → T ⊆ label r) ∧ p = ∑ r, n r • gen r

variable [Fintype J] [DecidableEq J] {M : Family J m}

theorem Regular.list (h : Regular M) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R), Nonempty (ListOf M R) := by
  classical
  choose S hs hfin using fun T => (AddSubmonoid.fg_iff (M T)).mp (h.finite T)
  let F (T : Finset J) := (hfin T).toFinset.filter fun p => p.1 ≠ 0
  let W := Σ T, {p // p ∈ F T}
  let g (r : W) := r.2.val
  let l (r : W) := r.1
  have hf (r : W) : g r ∈ S (l r) ∧ (g r).1 ≠ 0 := by
    simpa only [F,mem_filter,Set.Finite.mem_toFinset] using r.2.property
  have hm (r : W) : g r ∈ M (l r) := by
    rw [← hs]
    exact AddSubmonoid.subset_closure (hf r).1
  refine ⟨W,inferInstance,inferInstance,⟨g,l,fun r => Nat.pos_of_ne_zero (hf r).2,
    fun r => h.admissible _ _ (hm r),hm,?_⟩⟩
  intro T p
  constructor
  · intro he
    rw [← hs] at he
    induction he using AddSubmonoid.closure_induction with
    | zero => exact ⟨0,by simp,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      refine ⟨a+b,fun r hr => ?_,by simp [add_smul,Finset.sum_add_distrib]⟩
      by_cases hi : a r = 0
      · exact hb r (by simpa [hi] using hr)
      · exact ha r hi
    | mem p hp =>
      by_cases hz : p.1 = 0
      · have ht : p ∈ M T := by rw [← hs]; exact AddSubmonoid.subset_closure hp
        have he : p = 0 := Prod.ext hz (funext fun i =>
          Nat.eq_zero_of_le_zero ((h.admissible T _ ht i).trans_eq hz))
        exact ⟨0,by simp,by simp [he]⟩
      have hx : p ∈ F T := mem_filter.mpr ⟨(hfin T).mem_toFinset.mpr hp,hz⟩
      let k : W := ⟨T,⟨p,hx⟩⟩
      refine ⟨Pi.single k 1,fun r hr => ?_,?_⟩
      · by_cases hrk : r = k
        · subst r; exact le_refl _
        · exact (hr (Pi.single_eq_of_ne hrk _)).elim
      · rw [sum_eq_single k]
        · simp [g,k]
        · exact fun r _ he => by rw [Pi.single_eq_of_ne he,zero_smul]
        · simp
  · rintro ⟨n,hn,rfl⟩
    apply AddSubmonoid.sum_mem
    intro r _
    by_cases he : n r = 0
    · simp [he]
    · exact (M T).nsmul_mem (h.decreasing (hn r he) (hm r)) _

end FracDenom.Diagram
