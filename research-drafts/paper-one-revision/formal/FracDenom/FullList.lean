/-
Use one finite family of generators for the entire diagram.
The allowed settings of an individual copy form a principal ideal.
-/
import FracDenom.FullTable

open Finset
namespace FracDenom.Tables

variable {J M I : Type} [Fintype M] [DecidableEq M] {p k : ℕ}

structure ListOf (p k : ℕ) (D : Family J M) (R : Type) [Fintype R] where
  gen : R → Record M
  label : R → Finset J
  positive : ∀ r, 0 < (gen r).1
  valid : ∀ r, Valid p k (gen r)
  member : ∀ r, gen r ∈ D (label r)
  span : ∀ T p, p ∈ D T ↔ ∃ n : R → ℕ,
    (∀ r, n r ≠ 0 → T ⊆ label r) ∧ p = ∑ r, n r • gen r

variable [Fintype J] [DecidableEq J] {D : Family J M}

theorem Regular.list (h : Regular p k D) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R), Nonempty (ListOf p k D R) := by
  classical
  choose S hs hfin using fun T => (AddSubmonoid.fg_iff (D T)).mp (h.finite T)
  let F (T : Finset J) := (hfin T).toFinset.filter fun p => p.1 ≠ 0
  let W := Σ T, {p // p ∈ F T}
  let g (r : W) := r.2.val
  let l (r : W) := r.1
  have hf (r : W) : g r ∈ S (l r) ∧ (g r).1 ≠ 0 := by
    simpa only [F,mem_filter,Set.Finite.mem_toFinset] using r.2.property
  have hm (r : W) : g r ∈ D (l r) := by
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
      · have ht : p ∈ D T := by rw [← hs]; exact AddSubmonoid.subset_closure hp
        have he : p = 0 := (h.admissible T _ ht).zero hz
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
    · exact (D T).nsmul_mem (h.decreasing (hn r he) (hm r)) _

variable [Fintype I] (A : ListOf p k D I)

def ListOf.hull (T : Finset J) (z : Word M → ℝ) :=
  ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≠ 0 → T ⊆ A.label i) ∧
    (∑ i, c i * (k*(A.gen i).1:ℕ)) = 1 ∧ ∀ b, z b = ∑ i, c i * (A.gen i).2 b

omit [DecidableEq J] [Fintype J] in
theorem ListOf.apply (T : Finset J) (t : ℕ) (z : Word M → ℕ) :
    (t,z) ∈ D T ↔ ∃ c : I → ℕ, (∀ i, c i ≠ 0 → T ⊆ A.label i) ∧
    (∑ i, c i*(A.gen i).1) = t ∧ ∀ b, z b = ∑ i, c i*(A.gen i).2 b := by
  rw [A.span]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  simp only [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,funext_iff,Finset.sum_apply,Pi.smul_apply]
  exact and_congr eq_comm Iff.rfl

end FracDenom.Tables
