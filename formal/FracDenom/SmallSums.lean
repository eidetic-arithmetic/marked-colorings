/- Compile constant-arity sum equalities with linear cost. -/
import FracDenom.CountGlue

open Finset
namespace FracDenom.Count

abbrev Sum2Vars := GV (Bool × Fin 2) 1 1
def sum2Prog : Prog Sum2Vars := sumEq (fun i => (false,i)) (fun i => (true,i))

variable {X R : Type} [Fintype R] (row : R → Bool × Fin 2 → X)

def sum2Port (r : R) : Sum2Vars → Option X
  | Sum.inl i => some (row r i)
  | Sum.inr _ => none

noncomputable def sum2System : Prog (GlueVar (sum2Port row)) :=
  glueProg (sum2Port row) (fun _ => sum2Prog)

theorem sum2System_sound {s : ℝ} {u : GlueVar (sum2Port row) → ℝ}
    (h : (sum2System row).Sol s u) (r : R) :
    u (Sum.inl (row r (false,0))) + u (Sum.inl (row r (false,1))) =
      u (Sum.inl (row r (true,0))) + u (Sum.inl (row r (true,1))) := by
  have hs := glue_sound (sum2Port row) (fun _ => sum2Prog) h r
  have he := sumEq_sound (p := 1) (q := 1) (f := fun i => (false,i)) (g := fun i => (true,i)) hs.1
  have hm (i : Bool × Fin 2) : glueMap (sum2Port row) r (Sum.inl i) = Sum.inl (row r i) :=
    glueMap_some _ _ _ _ rfl
  simp only [Function.comp_apply,hm] at he
  change (∑ i : Fin 2, u (Sum.inl (row r (false,i)))) =
    ∑ i : Fin 2, u (Sum.inl (row r (true,i))) at he
  simpa only [Fin.sum_univ_two] using he

theorem sum2System_complete {s : ℕ} (z : X → ℕ) (hz : ∀ x, z x ≤ s)
    (he : ∀ r, z (row r (false,0)) + z (row r (false,1)) =
      z (row r (true,0)) + z (row r (true,1))) :
    ∃ u : GlueVar (sum2Port row) → ℕ, (sum2System row).Sol s u ∧
      ∀ x, u (Sum.inl x) = z x := by
  classical
  have hlocal : ∀ r, ∃ u : Sum2Vars → ℕ, sum2Prog.Sol s u ∧
      ∀ i, u (Sum.inl i) = z (row r i) := by
    intro r
    apply sumEq_complete (fun i => z (row r i)) (fun i => hz _)
    change (∑ i : Fin 2, z (row r (false,i))) = ∑ i : Fin 2, z (row r (true,i))
    simpa only [Fin.sum_univ_two] using he r
  choose a ha hap using hlocal
  refine glue_complete (sum2Port row) (fun _ => sum2Prog) z
    (fun x => ⟨Nat.zero_le _,hz x⟩) a ha ?_
  intro r v x hv
  cases v with
  | inl i =>
    have e : row r i = x := Option.some.inj hv
    rw [hap,e]
  | inr i => contradiction

theorem sum2System_cost [Fintype X] :
    Base3.cost (sum2System row) ≤ 12 + 6 * Fintype.card X + 1000 * Fintype.card R := by
  refine (glue_cost (sum2Port row) (fun _ => sum2Prog)).trans ?_
  have hc : Base3.cost sum2Prog ≤ 1000 := by decide
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply Nat.add_le_add_left
  rw [Nat.mul_comm 1000]
  exact Nat.mul_le_mul_left _ hc

def pinProg (z f : X) : Prog (GlueVar (sum2Port row)) :=
  ⟨[],[],[Sum.inl f],[Sum.inl z]⟩

noncomputable def pinnedSum2System (z f : X) : Prog (GlueVar (sum2Port row)) :=
  Prog.join [sum2System row,pinProg row z f]

theorem pinnedSum2_sound {s : ℝ} {u : GlueVar (sum2Port row) → ℝ} {z f : X}
    (h : (pinnedSum2System row z f).Sol s u) :
    (∀ r, u (Sum.inl (row r (false,0))) + u (Sum.inl (row r (false,1))) =
      u (Sum.inl (row r (true,0))) + u (Sum.inl (row r (true,1)))) ∧
      u (Sum.inl z) = 0 ∧ u (Sum.inl f) = s := by
  have hs := Prog.holds_join.1 h.1
  have h1 : (sum2System row).Sol s u := ⟨hs _ (by simp),h.2⟩
  have h2 : (pinProg row z f).Holds s u := hs _ (by simp)
  exact ⟨sum2System_sound row h1, h2.2.2.2 _ (by simp [pinProg]),
    h2.2.2.1 _ (by simp [pinProg])⟩

theorem pinnedSum2_complete {s : ℕ} (a : X → ℕ) (ha : ∀ x, a x ≤ s)
    (z f : X) (hz : a z = 0) (hf : a f = s)
    (he : ∀ r, a (row r (false,0)) + a (row r (false,1)) =
      a (row r (true,0)) + a (row r (true,1))) :
    ∃ u : GlueVar (sum2Port row) → ℕ, (pinnedSum2System row z f).Sol s u ∧
      ∀ x, u (Sum.inl x) = a x := by
  obtain ⟨u,hu,hm⟩ := sum2System_complete row a ha he
  refine ⟨u,⟨Prog.holds_join.2 ?_,hu.2⟩,hm⟩
  intro P hP
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl | rfl
  · exact hu.1
  · simp [pinProg,Prog.Holds,hm,hf,hz]

theorem pinnedSum2_cost [Fintype X] (z f : X) :
    Base3.cost (pinnedSum2System row z f) ≤ 18 + 6 * Fintype.card X + 1000 * Fintype.card R := by
  have h := sum2System_cost row
  unfold Base3.cost at h ⊢
  simp only [pinnedSum2System,Prog.join,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    pinProg,List.length_append,List.length_nil,List.length_cons]
  omega

end FracDenom.Count
