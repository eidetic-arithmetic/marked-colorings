import GraphCloneCore
namespace StahlGraphClone

def mass (xs : List (Vertex α)) : Nat := (xs.map Prod.snd).sum

theorem mass_perm {xs ys : List (Vertex α)} (h : xs.Perm ys) : mass xs = mass ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [mass] at ih ⊢; simp only [List.map_cons,List.sum_cons,ih]
  | swap x y xs => simp only [mass, List.map_cons, List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem mass_cons (x : Vertex α) (xs : List (Vertex α)) : mass (x::xs) = x.2 + mass xs := by
  rfl

theorem move_front {xs : List α} {x : α} (hx : x ∈ xs) : ∃ ys, xs.Perm (x::ys) := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst a
      exact ⟨as, List.Perm.refl _⟩
    · obtain ⟨ys,hp⟩ := ih h
      exact ⟨a::ys, (List.Perm.cons a hp).trans (List.Perm.swap _ _ _)⟩

theorem expose_nonadjacent (adj : α → α → Bool) (xs : List (Vertex α))
    (h : ¬ xs.Pairwise (fun u v => adj u.1 v.1 = true)) :
    ∃ u v rest, xs.Perm (u::v::rest) ∧ adj u.1 v.1 = false := by
  classical
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : ∀ b ∈ as, adj a.1 b.1 = true
    · have hh : ¬ as.Pairwise (fun u v => adj u.1 v.1 = true) := by
        intro hp
        exact h (List.pairwise_cons.mpr ⟨ha,hp⟩)
      obtain ⟨u,v,rest,hp,hn⟩ := ih hh
      refine ⟨u,v,a::rest,?_,hn⟩
      exact (List.Perm.cons a hp).trans
        ((List.Perm.swap _ _ _).trans (List.Perm.cons u (List.Perm.swap _ _ _)))
    · have hex : ∃ b ∈ as, adj a.1 b.1 = false := by
        apply Classical.byContradiction
        intro hn
        apply ha
        intro b hb
        cases hcase : adj a.1 b.1
        · exact False.elim (hn ⟨b,hb,hcase⟩)
        · rfl
      obtain ⟨b,hb,hn⟩ := hex
      obtain ⟨rest,hp⟩ := move_front hb
      exact ⟨a,b,rest,List.Perm.cons a hp,hn⟩

/-- From an arbitrary graph with positive integral part sizes, get a
complete graph on (possibly fewer) weighted labels, preserving total
vertex mass and not increasing the signed clique-count objective.
Only nonadjacent labels are merged, so each merge is an actual
independent blow-up of the induced subgraph on remaining labels. -/
theorem reduce_to_complete (adj : α → α → Bool) (symm : ∀ u v, adj u v = adj v u)
    (p : Nat) (fuel : Nat) (xs : List (Vertex α)) (hf : xs.length ≤ fuel)
    (hx : ∀ x ∈ xs, 0 < x.2) :
    ∃ ys : List (Vertex α), ys.Pairwise (fun u v => adj u.1 v.1 = true) ∧
      mass ys = mass xs ∧ (∀ y ∈ ys, 0 < y.2) ∧
      objective adj p ys ≤ objective adj p xs := by
  induction fuel generalizing xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨[], by simp, rfl, by simp, Int.le_refl _⟩
  | succ fuel ih =>
    by_cases hc : xs.Pairwise (fun u v => adj u.1 v.1 = true)
    · exact ⟨xs,hc,rfl,hx,Int.le_refl _⟩
    · obtain ⟨⟨u,s⟩,⟨v,t⟩,rest,hperm,hn⟩ := expose_nonadjacent adj xs hc
      have hlen := hperm.length_eq
      simp only [List.length_cons] at hlen
      have hr : ∀ x ∈ rest, 0 < x.2 := by
        intro x hm
        apply hx x
        exact hperm.mem_iff.mpr (by simp [hm])
      have hs : 0 < s := hx (u,s) (hperm.mem_iff.mpr (by simp))
      have ht : 0 < t := hx (v,t) (hperm.mem_iff.mpr (by simp))
      have hmass := mass_perm hperm
      simp only [mass_cons] at hmass
      have ho := objective_perm adj symm p hperm
      rcases clone_front adj p u v s t rest hn with hcl | hcl
      · obtain ⟨ys,hy,hm,hpos,hopt⟩ := ih ((u,s+t)::rest) (by simp; omega)
          (by intro x hmem; rcases List.mem_cons.mp hmem with h | h
              · subst x; simp; omega
              · exact hr x h)
        refine ⟨ys,hy,?_,hpos,?_⟩
        · rw [hm,mass_cons]; omega
        · omega
      · obtain ⟨ys,hy,hm,hpos,hopt⟩ := ih ((v,s+t)::rest) (by simp; omega)
          (by intro x hmem; rcases List.mem_cons.mp hmem with h | h
              · subst x; simp; omega
              · exact hr x h)
        refine ⟨ys,hy,?_,hpos,?_⟩
        · rw [hm,mass_cons]; omega
        · omega

#print axioms mass_perm
#print axioms move_front
#print axioms expose_nonadjacent
#print axioms reduce_to_complete
end StahlGraphClone
