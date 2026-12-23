/-
Among all connected nonbipartite graphs, without a degree or width
bound, the maximal profiles are the three-parameter laws of full
size. Every law on the frontier has a subcubic width two realization.
-/
import FracDenom.TwoOrder

open SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {i j : V} {r u l N : ℕ} {p : Parameters}

theorem First.floor (h : First G r) {s n z : ℕ} (hy : pairCount G i j s n z) :
    2*s ≤ n := by
  obtain ⟨x,y,e⟩ := h.edge
  obtain ⟨Ω,t,d,c,hn,_⟩ := hy
  exact edge_lower e ⟨Ω,t,hn,⟨c⟩⟩

theorem Parameters.eq (h : Spectrum G i j p.r (p.r-p.a) p.b) (hf : First G p.r) :
    pairCount G i j = p.law := by
  funext s n z
  apply propext
  by_cases hn : 2*s ≤ n
  · obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h.test,law,Nat.add_sub_cancel_left,Nat.sub_sub_self p.left,and_iff_right hn]
  · exact iff_of_false (fun t => hn (hf.floor t)) (fun t => hn t.1)

theorem Parameters.realize (p : Parameters) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (i j : V),
      Fintype.card V = p.size ∧ i ≠ j ∧ G.Connected ∧ First G p.r ∧
      TreewidthLE (G ⊔ edge i j) 2 ∧ DegLE (G ⊔ edge i j) 3 ∧ pairCount G i j = p.law := by
  have := p.pos
  have := p.left
  have := p.sum
  obtain ⟨W,t,H,x,y,hw,hc,ht,hd,hf,hs⟩ :=
    sharp (l := p.r-p.a) (by omega : 0 < p.r) (by omega) p.right
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨Ω,t',d,c,_,he⟩ := hs.ends.low
    have hh : c.joint x x = p.r-p.a := he ()
    have := ((c.joint_full (a := x)).mpr rfl).symm.trans hh
    omega
  exact ⟨W,t,H,x,y,by unfold size; omega,hxy,hc,hf,ht,hd,eq hs hf⟩

theorem First.dominate [Fintype V] (h : First G r) (hc : G.Connected) (he : i ≠ j) :
    ∃ p : Parameters, p.r = r ∧ p.size ≤ Fintype.card V ∧ pairCount G i j ≤ p.law := by
  obtain ⟨x,y,a,b,hx,hy,hn⟩ := h.split hc i j
  have ha : 0 < a := by
    by_contra hn
    exact he (Walk.eq_of_length_eq_zero (p := x) (by omega))
  have hr := h.pos
  have hs := h.size
  let p : Parameters := ⟨r,min a r,min b r,by omega,by omega,by omega,by omega⟩
  refine ⟨p,rfl,by simp [p,Parameters.size]; omega,?_⟩
  intro s n z hz
  obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le (h.floor hz)
  obtain ⟨hm,hd,hl,hu⟩ := necessary hz
  obtain ⟨v,c,hl'⟩ := h.1
  have h₁ := hd c hl'
  have h₂ := hl x hx
  have h₃ := hu y hy
  simp only [p,Parameters.law,Nat.add_sub_cancel_left,min_def]
  split_ifs <;> omega

/-- Restrict the cardinality by a predicate, so both the exact
and the upper-budget versions are covered. -/
def Realized (C : ℕ → Prop) (P : Profile) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (i j : V),
    C (Fintype.card V) ∧ i ≠ j ∧ G.Connected ∧ (∃ m, Loop G m) ∧ pairCount G i j = P

def Frontier (C : ℕ → Prop) (P : Profile) :=
  Realized C P ∧ ∀ Q, Realized C Q → P ≤ Q → Q ≤ P

variable {P : Profile} {C : ℕ → Prop}

theorem Parameters.realized (hc : C p.size) : Realized C p.law := by
  obtain ⟨W,t,H,x,y,hw,he,hg,hf,_,_,hp⟩ := p.realize
  exact ⟨W,t,H,x,y,hw.symm ▸ hc,he,hg,⟨_,hf.1⟩,hp⟩

theorem Realized.dominate (h : Realized C P) (hn : ∀ k, C k → k ≤ N) :
    ∃ p : Parameters, p.size = N ∧ P ≤ p.law := by
  obtain ⟨W,t,H,x,y,hw,he,hg,⟨m,hm⟩,rfl⟩ := h
  rcases alternatives H with hb|⟨r,hf⟩
  · exact (hb _ hm).elim
  obtain ⟨p,_,hs,hp⟩ := hf.dominate hg he
  obtain ⟨q,hq,hu⟩ := p.extend (hs.trans (hn _ hw))
  exact ⟨q,hq,hp.trans hu⟩

theorem frontier (hc : C N) (hn : ∀ k, C k → k ≤ N) :
    Frontier C P ↔ ∃ p : Parameters, p.size = N ∧ P = p.law := by
  constructor
  · rintro ⟨h,hm⟩
    obtain ⟨p,he,hp⟩ := h.dominate hn
    have ht : C p.size := he.symm ▸ hc
    exact ⟨p,he,le_antisymm hp (hm _ (Parameters.realized ht) hp)⟩
  · rintro ⟨p,rfl,rfl⟩
    refine ⟨Parameters.realized hc,?_⟩
    intro Q hq he
    obtain ⟨q,hs,ht⟩ := hq.dominate hn
    obtain rfl := Parameters.identify (he.trans ht) hs.le
    exact ht

theorem exact_frontier (N : ℕ) (P : Profile) :
    Frontier (fun k => k = N) P ↔ ∃ p : Parameters, p.size = N ∧ P = p.law :=
  frontier rfl (fun _ e => e.le)

theorem budget_frontier (N : ℕ) (P : Profile) :
    Frontier (fun k => k ≤ N) P ↔ ∃ p : Parameters, p.size = N ∧ P = p.law :=
  frontier le_rfl (fun _ e => e)

end FracDenom.Two
