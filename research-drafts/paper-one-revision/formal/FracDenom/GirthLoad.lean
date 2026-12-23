/-
Incoming capacity and one reservation for every remaining outgoing
request. The partial graph may use extra edges. Only links projecting
to the given base graph will be retained at the end.
-/
import FracDenom.GirthAdd
import FracDenom.GirthCuts

open SimpleGraph Finset Classical
namespace FracDenom.Girth

def cap (p : ℕ) := 8*p^3*quota p
def limit (p : ℕ) := cap p + p*quota p

theorem cap_pos {p : ℕ} (hp : 0 < p) : 0 < cap p := by
  unfold cap quota
  positivity

variable {P V : Type} {p n g r : ℕ}

def source (t : Request P n p) : Point P n := (t.1.1,t.2.1)
def target (t : Request P n p) (b : Fin n) : Point P n := (t.1.2,b)

noncomputable def pending (s : Finset (Request P n p)) (x : Point P n) : ℕ :=
  ∑ t ∈ s, if x = source t then 1 else 0

theorem grew [Fintype V] (G : SimpleGraph V) (a b x : V) :
    (nbr (G ⊔ edge a b) x).card ≤ (nbr G x).card +
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  let f (u v : V) := if x = u then ({v} : Finset V) else ∅
  have hf (u v) : (f u v).card = if x = u then 1 else 0 := by unfold f; split <;> simp
  have sub : nbr (G ⊔ edge a b) x ⊆ nbr G x ∪ f a b ∪ f b a := by
    intro y hy
    rw [mem_union,mem_union,mem_nbr]
    rcases mem_nbr.mp hy with h | h
    · exact Or.inl (Or.inl h)
    rcases ((edge_adj ..).mp h).1 with ⟨h₁,rfl⟩|⟨h₁,rfl⟩
    · exact Or.inl (Or.inr (by simp [f,h₁]))
    · exact Or.inr (by simp [f,h₁])
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  rw [← hf a b,← hf b a]
  exact Nat.add_le_add_right (card_union_le ..) _

structure State (P : Type) (n : ℕ) where
  G : SimpleGraph (Point P n)
  load : Point P n → ℕ

noncomputable def State.next (v : State P n) (t : Request P n p) (b : Fin n) : State P n :=
  ⟨v.G ⊔ edge (source t) (target t b),
   fun x => v.load x + if x = target t b then 1 else 0⟩

variable [Fintype P]

structure Ready (g : ℕ) (s : Finset (Request P n p)) (v : State P n) : Prop where
  wide : g ≤ v.G.egirth
  space : ∀ x, v.load x ≤ cap p
  used : (∑ x, v.load x) + s.card ≤ p^2*n*quota p
  reserved : ∀ x, (nbr v.G x).card + pending s x ≤ p*quota p + v.load x

theorem pending_all (hP : Fintype.card P ≤ p) (x : Point P n) :
    pending (univ : Finset (Request P n p)) x ≤ p*quota p := by
  rw [pending,sum_boole,Nat.cast_id]
  have hd : (univ.filter fun t : Request P n p => x = source t) =
      ({x.1} ×ˢ univ) ×ˢ ({x.2} ×ˢ univ) := by
    ext t
    rw [mem_filter,mem_product,mem_product,mem_product]
    simp only [mem_singleton,mem_univ,true_and,and_true,source,Prod.ext_iff,eq_comm]
  rw [hd]
  simpa using Nat.mul_le_mul_right (quota p) hP

def initial (P : Type) (n : ℕ) : State P n := ⟨⊥,fun _ => 0⟩

theorem begin_at (hP : Fintype.card P ≤ p) (g n : ℕ) :
    Ready g (univ : Finset (Request P n p)) (initial P n) where
  wide := by simp [initial]
  space := fun _ => Nat.zero_le _
  used := by
    simp only [Request,initial,sum_const_zero,zero_add,card_univ,Fintype.card_prod,
      Fintype.card_fin,pow_two,← mul_assoc]
    gcongr
  reserved := by
    intro x
    simpa [initial,nbr] using pending_all hP (n := n) x

variable {s : Finset (Request P n p)} {v : State P n} {t : Request P n p}

theorem Ready.degree (h : Ready g s v) : DegLE v.G (limit p) := by
  intro x
  rw [← card_nbr]
  unfold limit
  have := h.reserved x
  have := h.space x
  omega

theorem Ready.next (h : Ready g (insert t s) v) (ht : t ∉ s) {b : Fin n}
    (hv : v.load (target t b) < cap p) (he : Far v.G g (source t) (target t b)) :
    Ready g s (v.next t b) where
  wide := he.add h.wide
  space := by
    intro x
    simp only [State.next]
    split
    · subst x; exact hv
    · simpa using h.space x
  used := by
    simp only [State.next,sum_add_distrib]
    rw [sum_boole]
    simp only [filter_eq',mem_univ,ite_true,card_singleton,Nat.cast_id]
    have hc := h.used
    rw [card_insert_of_notMem ht] at hc
    omega
  reserved := by
    intro x
    have hc := h.reserved x
    rw [pending,sum_insert ht] at hc
    have := grew v.G (source t) (target t b) x
    simp only [State.next,pending]
    by_cases ha : x = source t <;> by_cases hb : x = target t b <;>
      simp only [ha,hb,ite_true,ite_false] at hc this ⊢ <;> omega

end FracDenom.Girth
