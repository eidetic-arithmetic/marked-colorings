/-
Sparse links of bounded degree and prescribed girth. The bound on
the degree depends only on the number of base vertices.
-/
import FracDenom.GirthMenu

open Finset SimpleGraph Classical
namespace FracDenom.Girth

variable {P : Type} {p n g r : ℕ} {R : SimpleGraph P}
    {v : State P n} {s : Finset (Request P n p)}

def fails (v : State P n) (e : Cut P n) := missed v.G e

theorem child_bound (hp : 0 < p) (hr : 0 < r) (hn : n = 8*p*r)
    {B : Finset (Fin n)} (hb : n ≤ B.card + 2*r) (t : Request P n p)
    {e : Cut P n} (he : Threat R p e) :
    (∀ b ∈ B, fails (v.next t b) e → fails v e) ∧
      ↑(B.filter (fun b => fails (v.next t b) e)).card ≤ (B.card : ℝ) * rate t e := by
  refine ⟨fun _ _ h a ha b hb hadj => h a ha b hb (Or.inl hadj),?_⟩
  unfold rate
  split
  · rename_i ht
    have hsub : B.filter (fun b => fails (v.next t b) e) ⊆ e.2.2 := by
      intro b hh
      by_contra hb
      apply (mem_filter.mp hh).2 _ ht.2 b hb
      have hne : source t ≠ target t b := by
        intro h
        have hh := congrArg Prod.fst h
        simp only [source,target,ht.1] at hh
        exact he.link.ne hh
      apply Or.inr
      rw [edge_adj]
      simp only [source,target,ht.1] at hne ⊢
      exact ⟨Or.inl ⟨trivial,trivial⟩,hne⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (menu_bound hp hn hr hb he.holes he.large)
  · rw [mul_one]
    exact Nat.cast_le.mpr (card_filter_le ..)

structure Links (R : SimpleGraph P) (p : ℕ) (G : SimpleGraph (Point P n)) : Prop where
  projects : ∀ {x y}, G.Adj x y → R.Adj x.1 y.1
  hit : ∀ {i j}, R.Adj i j → ∀ (A B : Finset (Fin n)), 0 < A.card →
    n ≤ 2*p*B.card → n-B.card ≤ 2*p*A.card → ∃ a ∈ A, ∃ b ∈ B, G.Adj (i,a) (j,b)

theorem links_of_not_missed (h : ∀ e : Cut P n, Threat R p e → ¬ fails v e) :
    Links R p (v.G ⊓ R.comap Prod.fst) := by
  refine ⟨fun he => he.2,?_⟩
  intro i j hij A B ha hb hh
  let e : Cut P n := ((i,j),A,Bᶜ)
  have hc : Bᶜ.card = n-B.card := by rw [card_compl,Fintype.card_fin]
  have hl : n - Bᶜ.card = B.card := by
    rw [hc,Nat.sub_sub_self ((card_le_univ _).trans_eq (Fintype.card_fin n))]
  have he : Threat R p e := ⟨hij,ha,by simpa only [e,hl] using hb,by simpa only [e,hc] using hh⟩
  by_contra! hn
  apply h e he
  intro a h₁ b h₂ adj
  have hm : b ∈ B := by simpa [e] using h₂
  exact hn a h₁ b hm ⟨adj,hij⟩

variable [Fintype P]

theorem sparse (hP : Fintype.card P ≤ p) (hp : 0 < p) (R : SimpleGraph P)
    (hr : (limit p + 1)^g ≤ r) (hn : n = 8*p*r) :
    ∃ G : SimpleGraph (Point P n), Links R p G ∧ DegLE G (limit p) ∧ g ≤ G.egirth := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hn' : 0 < n := by rw [hn]; positivity
  have goal : ∃ v : State P n, Ready g (∅ : Finset (Request P n p)) v ∧
      ∀ e ∈ cuts R p n, ¬ fails v e := by
    refine avoid_of_sum (cuts R p n) fails rate (Fin n) (Ready g)
      (rate_nn hp) ?_ (begin_at hP g n) (total_risk hP hp hn' R)
    intro t s ht v h
    obtain ⟨B,hb,hf⟩ := h.options hp hn hr t
    have hh : 8*r ≤ n := by rw [hn]; gcongr; exact Nat.le_mul_of_pos_right _ hp
    have hv : Ready g (insert t s) v := by convert h using 3
    refine ⟨B,v.next t,card_pos.mp (by omega),fun b he => hv.next ht (hf b he).1 (hf b he).2,?_⟩
    exact fun _ he => child_bound hp hr' hn hb t (mem_cuts.mp he)
  obtain ⟨v,hv,he⟩ := goal
  exact ⟨_,links_of_not_missed (fun e h => he e (mem_cuts.mpr h)),
    DegLE.mono inf_le_left hv.degree, hv.wide.trans (egirth_anti inf_le_left)⟩

end FracDenom.Girth
