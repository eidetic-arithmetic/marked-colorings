/-
Which lines can repeat a name of the two-layer shapes?
-/
import FracDenom.TwoBlockOne

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}
variable {U : I → Finset (Finset V)}

theorem endpoints (n : a ≠ b) (q : ({x,y} : Finset V) = {a,b}) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have h : a ∈ ({x,y} : Finset V) := by rw [q]; simp
  have k : b ∈ ({x,y} : Finset V) := by rw [q]; simp
  simp only [mem_insert,mem_singleton] at h k
  grind

theorem pair_along (n : a ≠ b) (p : Ball U a b r) (w : Along U C x) :
    (x = a ∧ Has C b) ∨ (x = b ∧ Has C a) := by
  obtain ⟨j,k,d,u,v⟩ := w
  have t : ∃ i, ({x,C i} : Finset V) = {a,b} := by
    by_cases h : j = r
    · exact ⟨k,(p v).2 (by grind)⟩
    exact ⟨j,(p u).2 h⟩
  obtain ⟨i,y⟩ := t
  rcases endpoints n y with ⟨z,h⟩|⟨z,h⟩
  · exact .inl ⟨z,i,h⟩
  exact .inr ⟨z,i,h⟩

theorem pair_vary (g : Function.Injective A) (p : Ball U a b r) (w : Vary U A y s) :
    s = r := by
  obtain ⟨i,k,n,u,v⟩ := w
  by_contra h
  have e := ((p u).2 h).trans ((p v).2 h).symm
  rw [pair_comm (A i),pair_comm (A k)] at e
  exact n (g (same_end.mp e))

theorem tip_along (g : Function.Injective C) (n : a ≠ b) (p : Tip U a b d r)
    (w : Along U C x) :
    x = d ∨ ((x = a ∧ C r = b) ∨ (x = b ∧ C r = a)) ∧ Has C d := by
  obtain ⟨i,k,l,u,v⟩ := w
  by_cases f : x = d
  · exact .inl f
  have h (j) (w : {x,C j} ∈ U j) (a' : j ≠ r) : C j = d := by
    have z : d ∈ ({x,C j} : Finset V) := by rcases (p w).2 a' with m|m <;> simp [m]
    exact (mem_singleton.mp ((mem_insert.mp z).resolve_left (Ne.symm f))).symm
  have y (j) (w : {x,C j} ∈ U j) (t : j ≠ r) (e : {x,C r} ∈ U r) :
      ({x,C r} : Finset V) = {a,b} ∧ Has C d := by
    have d' := h j w t
    have u := g.ne t
    exact ⟨(p e).1.resolve_left (by simp [Ne.symm f,show d ≠ C r by grind]),j,d'⟩
  have q : ({x,C r} : Finset V) = {a,b} ∧ Has C d := by
    by_cases t : i = r
    · subst i
      exact y k v l.symm u
    by_cases j : k = r
    · subst k
      exact y i u l v
    exact (l (g ((h i u t).trans (h k v j).symm))).elim
  exact .inr ⟨endpoints n q.1,q.2⟩

theorem tip_vary (g : Function.Injective A) (n : a ≠ b) (p : Tip U a b d r)
    (w : Vary U A y s) :
    y = d ∨ s = r ∧ ((y = a ∧ Both A b d) ∨ (y = b ∧ Both A a d)) := by
  obtain ⟨i,k,l,u,v⟩ := w
  by_cases f : y = d
  · exact .inl f
  have h (j) (w : {A j,y} ∈ U s) (a' : s ≠ r) : A j = d := by
    have z : d ∈ ({A j,y} : Finset V) := by rcases (p w).2 a' with m|m <;> simp [m]
    exact ((mem_insert.mp z).resolve_right (by simp [Ne.symm f])).symm
  have q : s = r := by
    by_contra t
    exact l (g ((h i u t).trans (h k v t).symm))
  have j (w) (e : {A w,y} ∈ U s) :
      A w = d ∨ (A w = a ∧ y = b) ∨ (A w = b ∧ y = a) := by
    rcases (p e).1 with m|m
    · exact .inl ((mem_insert.mp m).resolve_right (by simp [Ne.symm f])).symm
    exact .inr (endpoints n m)
  have := j i u
  have := j k v
  have := has_apply A i
  have := has_apply A k
  have := g.ne l
  unfold Both
  grind

end FracDenom.TwoBlock
