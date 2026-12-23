/-
Classification of the residual cover after all possible uniform layers are removed.
-/
import FracDenom.EdgeGridTip

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}

omit [Fintype I] [Fintype V] in
theorem third (n : a ≠ b) (k : Z.card = 3) (h : {a,b} ⊆ Z) :
    ∃ d, a ≠ d ∧ b ≠ d ∧ Z = {a,b,d} := by
  have q : (Z \ {a,b}).card = 1 := by rw [card_sdiff_of_subset h,k,card_pair n]
  obtain ⟨d,y⟩ := card_eq_one.mp q
  have u : d ∈ Z \ {a,b} := by simp [y]
  obtain ⟨v,t⟩ := mem_sdiff.mp u
  simp only [mem_insert,mem_singleton,not_or] at t
  have he := sdiff_union_of_subset h
  rw [y,singleton_union,insert_comm,pair_comm d b] at he
  exact ⟨d,Ne.symm t.1,Ne.symm t.2,he.symm⟩

theorem Cover.triple (p : Cover 2 P R M T)
    (k : (zeros P).card = 3) (w : (zeros R).card = 1) (m : M.card = 2) :
    ∃ a b d r u₁ u₂, Triple P R M T a b d r u₁ u₂ := by
  obtain ⟨r,hr⟩ := p.zr
  obtain ⟨o,ho,h⟩ := p.find_two k m hr
  obtain ⟨a,b,n,y⟩ := card_eq_two.mp h
  obtain ⟨d,q,t,l⟩ := third n k (by rw [← y]; exact filter_subset ..)
  obtain ⟨u,j,g⟩ := second m ho
  have row (s) : R s = if s = r then 0 else 1 := by
    split
    next hsr => exact hsr ▸ hr
    next hsr =>
      have : R s ≠ 0 := fun z => hsr
        (card_le_one.mp w.le s (mem_zeros.mpr z) r (mem_zeros.mpr hr))
      have := p.binary.2 s
      omega
  have z : Ball (T o) a b r := by
    have ha : a ∈ active (T o) (zeros P) r := by simp [y]
    have hb : b ∈ active (T o) (zeros P) r := by simp [y]
    exact fun _ _ he => (p.free o ho).force_pair (mem_filter.mp ha).2 (mem_filter.mp hb).2 n he
  have v : d ∈ zeros P := by simp [l]
  refine ⟨a,b,d,r,o,u,n,q,t,l,p.binary.1,row,j,g,z,p.tip g j z hr n q t l ?_⟩
  obtain ⟨a',i,r'⟩ := p.trigger (mem_zeros.mp v) hr
  rw [g,mem_insert,mem_singleton] at i
  rcases i with e|e
  · subst a'
    have hd : d ∈ active (T o) (zeros P) r := mem_filter.mpr ⟨v,r'⟩
    simp [y,q.symm,t.symm] at hd
  exact e ▸ r'

theorem Cover.classify (p : Cover h P R M T) :
    h = 0 ∨ (h = 1 ∧ One P R M T) ∨ (h = 2 ∧
      ((∃ a b i, Twins P R M T a b i) ∨ (∃ a b d r u₁ u₂, Triple P R M T a b d r u₁ u₂))) := by
  have h2 := p.ceiling
  interval_cases h
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl,p.one⟩)
  refine .inr (.inr ⟨rfl,?_⟩)
  rcases p.two_sizes with ⟨z,m⟩|⟨z,w,m⟩
  · exact .inl (p.twins z m)
  exact .inr (p.triple z w m)

end FracDenom.EdgeGrid
