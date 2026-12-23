/-
Every two adjacent base vertices induce a connected bipartite
graph on the two fibers, using only the two directed cut estimates.
-/
import FracDenom.GirthFace

open Finset SimpleGraph Classical
namespace FracDenom.Girth

variable {P : Type} {n p : ℕ} {R : SimpleGraph P} {G : SimpleGraph (Point P n)}
    {v w : P}

noncomputable def seen (G : SimpleGraph (Point P n)) (x : Point P n) (v : P) :=
  univ.filter fun i => G.Reachable x (v,i)

@[simp] theorem mem_seen {x : Point P n} {i : Fin n} :
    i ∈ seen G x v ↔ G.Reachable x (v,i) := by simp [seen]

theorem majority_bound (hp : 0 < p) {j : ℕ} (hj : 2*j ≤ n) : n ≤ 2*p*(n-j) := by
  calc
    _ ≤ 2*(n-j) := by omega
    _ ≤ _ := by gcongr; exact Nat.le_mul_of_pos_right _ hp

variable (h : Links R p G) (hp : 0 < p)
include h hp

theorem Links.many {x : Point P n} (e : R.Adj v w) (ha : 0 < (seen G x v).card)
    (hb : 2*(seen G x w).card ≤ n) : (seen G x v).card < (seen G x w).card := by
  let A := seen G x v
  let B := seen G x w
  have hu : Bᶜ.card = n - B.card := by rw [card_compl,Fintype.card_fin]
  by_contra! he
  have h₁ : n ≤ 2*p*Bᶜ.card := by rw [hu]; exact majority_bound hp hb
  have h₂ : n - Bᶜ.card ≤ 2*p*A.card := by
    rw [hu,Nat.sub_sub_self ((card_le_univ B).trans_eq (Fintype.card_fin n))]
    exact he.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨i,hi,j,hj,he⟩ := h.hit e A Bᶜ ha h₁ h₂
  exact (mem_compl.mp hj) (mem_seen.mpr ((mem_seen.mp hi).trans he.reachable))

theorem Links.most (e : R.Adj v w) (i : Fin n) : n < 2*(seen G (v,i) v).card := by
  have ha : 0 < (seen G (v,i) v).card :=
    card_pos.mpr ⟨i,mem_seen.mpr (Reachable.refl _)⟩
  by_contra! h₁
  by_cases hb : 2*(seen G (v,i) w).card ≤ n
  · have h₂ := h.many hp e ha hb
    exact (h.many hp e.symm (ha.trans h₂) h₁).not_ge h₂.le
  · have h₂ := h.many hp (x := (v,i)) e.symm (by omega) h₁
    omega

theorem Links.same (e : R.Adj v w) (i j : Fin n) : G.Reachable (v,i) (v,j) := by
  have hi := h.most hp e i
  have hj := h.most hp e j
  have hn : ¬ Disjoint (seen G (v,i) v) (seen G (v,j) v) := by
    intro hd
    have := card_le_univ (seen G (v,i) v ∪ seen G (v,j) v)
    rw [card_union_of_disjoint hd,Fintype.card_fin] at this
    omega
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hn
  exact (mem_seen.mp ha).trans (mem_seen.mp hb).symm

theorem Links.connected [Nontrivial P] (hn : 0 < n) (hc : R.Connected) : G.Connected := by
  have near (x : P) : ∃ y, R.Adj x y := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨w⟩ := hc.preconnected x y
    obtain ⟨z,hz,_,_⟩ := w.exists_eq_cons_of_ne hy.symm
    exact ⟨z,hz⟩
  obtain ⟨v⟩ := hc.nonempty
  refine @Connected.mk _ _ ?_ ⟨(v,⟨0,hn⟩)⟩
  rintro ⟨a,i⟩ ⟨b,j⟩
  obtain ⟨w⟩ := hc.preconnected a b
  clear v
  induction w generalizing i with
  | nil =>
    exact h.same hp (near _).choose_spec i j
  | cons e _ ih =>
    obtain ⟨k,l,he⟩ := h.touches hp hn e
    exact (h.same hp e i k).trans (he.reachable.trans (ih l))

end FracDenom.Girth
