import RUP
namespace StahlRUP

/-- Unlike checkProof, the prefix checker checks every addition, including
    those before (or after) an empty clause. Its output is semantically implied. -/
def extend : Formula → List Step → Formula
  | f, [] => f
  | f, s :: ss => extend (f.push s.clause) ss

def checkPrefix : Formula → List Step → Bool
  | _, [] => true
  | f, s :: ss =>
    checkRUP f s.clause s.hints s.last &&
      checkPrefix (f.push s.clause) ss

theorem model_push (f : Formula) (v : Valuation) (c : Clause)
    (h : Model v f) (hc : Satisfies v c) : Model v (f.push c) := by
  intro d hd
  rcases Array.mem_push.mp hd with hd | hd
  · exact h d hd
  · simpa [hd] using hc

theorem prefix_sound (f : Formula) (ss : List Step)
    (h : checkPrefix f ss = true) (v : Valuation) (hm : Model v f) :
    Model v (extend f ss) := by
  induction ss generalizing f with
  | nil => exact hm
  | cons s ss ih =>
    simp only [checkPrefix, Bool.and_eq_true] at h
    change Model v (extend (f.push s.clause) ss)
    exact ih _ h.2 (model_push _ _ _ hm (checkRUP_sound _ _ _ _ h.1 _ hm))

theorem extend_append (f : Formula) (xs ys : List Step) :
    extend f (xs ++ ys) = extend (extend f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons s ss ih => exact ih (f.push s.clause)

theorem checkPrefix_append (f : Formula) (xs ys : List Step)
    (hx : checkPrefix f xs = true) (hy : checkPrefix (extend f xs) ys = true) :
    checkPrefix f (xs ++ ys) = true := by
  induction xs generalizing f with
  | nil => exact hy
  | cons s ss ih =>
    simp only [checkPrefix, Bool.and_eq_true, List.cons_append] at hx ⊢
    exact ⟨hx.1, ih _ hx.2 hy⟩

theorem chunks_unsat (f : Formula) (pre : List Step) (last : Step)
    (hp : checkPrefix f pre = true)
    (hl : checkRUP (extend f pre) last.clause last.hints last.last = true)
    (he : last.clause = []) : ¬ ∃ v, Model v f := by
  intro ⟨v, hm⟩
  have hc := checkRUP_sound _ _ _ _ hl v (prefix_sound _ _ hp v hm)
  simp [he, Satisfies] at hc

/-- Local certificates refer to a smaller subset of the currently proved
    clauses, with arbitrary reindexing. The subset relation must itself be proved. -/
theorem local_rup_sound (f localF : Formula) (target : Clause) (hs : List Hint)
    (last : Nat) (hsub : ∀ c ∈ localF, c ∈ f)
    (h : checkRUP localF target hs last = true) :
    ∀ v, Model v f → Satisfies v target := by
  intro v hm
  exact checkRUP_sound _ _ _ _ h v (fun c hc => hm c (hsub c hc))

#print axioms prefix_sound
#print axioms checkPrefix_append
#print axioms chunks_unsat
#print axioms local_rup_sound
end StahlRUP
