/-
At price three every pair of cut constraints is compatible,
regardless of the lists used on the two sides.
-/
import FracDenom.TwoEdges
import FracDenom.ThetaCell
import FracDenom.Reach

open SimpleGraph Finset
namespace FracDenom.Theta

variable {V : Type} {G : SimpleGraph V}

/-- The induced graph, using finsets for its order. -/
def part (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  G.comap Subtype.val

theorem three_fold [Fintype V] [DecidableEq V] (h : fracChromaticNumber G ≤ 3) :
    ∃ s : ℕ, 0 < s ∧ HasFold G s (3*s) := by
  obtain ⟨s,hs,⟨n,hf,he⟩,_⟩ := small_tight_fold G
  refine ⟨s,hs,hf.pad ?_⟩
  have hn : (n : ℝ) ≤ 3*s := he.trans_le (mul_le_mul_of_nonneg_right h (by positivity))
  exact_mod_cast hn

variable [Fintype V] [DecidableEq V] {S : Finset V}

omit [Fintype V] in
theorem side_lists (hs : S.Nonempty) {s : ℕ} (h : HasFold (part G S) s (3*s)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (X : V → Finset Ω),
      Fintype.card Ω = 2*s+s ∧ (∀ x, (X x).card = s) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → Disjoint (X x) (X y) := by
  classical
  obtain ⟨a,ha⟩ := hs
  obtain ⟨Ω,t,hn,⟨f⟩⟩ := h
  let i (x : V) : S := if h : x ∈ S then ⟨x,h⟩ else ⟨a,ha⟩
  refine ⟨Ω,t,inferInstance,fun x => f.colors (i x),by omega,fun x => f.size _,?_⟩
  intro x hx y hy e
  apply f.separate
  change G.Adj (i x).val (i y).val
  simp [i,hx,hy,e]

def orient (S : Finset V) (a b : V) := if a ∈ S then (a,b) else (b,a)

omit [Fintype V] in
theorem dir_cut {x y a b : V} (hx : x ∈ S) (hy : y ∉ S) (h : Ends x y a b) :
    (x,y) = orient S a b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [orient,hx,hy]

theorem two_cut (a b u v : V) (hs : S.Nonempty) (ht : Sᶜ.Nonempty)
    (he : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → Ends x y a b ∨ Ends x y u v)
    (h₁ : fracChromaticNumber (part G S) ≤ 3) (h₂ : fracChromaticNumber (part G Sᶜ) ≤ 3) :
    fracChromaticNumber G ≤ 3 := by
  obtain ⟨l,hl,hf⟩ := three_fold h₁
  obtain ⟨m,hm,hg⟩ := three_fold h₂
  let s := l*m
  have h₃ : 0 < s := Nat.mul_pos hl hm
  have h₄ : HasFold (part G S) s (3*s) := by
    simpa only [show m*l = s by unfold s; ring,show m*(3*l) = 3*s by unfold s; ring] using hf.mul m
  have h₅ : HasFold (part G Sᶜ) s (3*s) := by
    simpa only [show l*(3*m) = 3*s by unfold s; ring] using hg.mul l
  obtain ⟨Ω,t,d,X,hn,hx,hX⟩ := side_lists hs h₄
  obtain ⟨U,j,k,Y,hn',hy,hY⟩ := side_lists ht h₅
  let p := orient S a b
  let q := orient S u v
  have hA := card_le_card (inter_subset_left (s₁ := X p.1) (s₂ := X q.1))
  have hB := card_le_card (inter_subset_left (s₁ := Y p.2) (s₂ := Y q.2))
  rw [hx] at hA
  rw [hy] at hB
  obtain ⟨e,hp,hq⟩ := (Two.two_edges hn hn' (hx p.1) (hx q.1) (hy p.2) (hy q.2)).mpr (by omega)
  let R (z : V) := (Y z).map e.toEmbedding
  let L (z : V) := if z ∈ S then X z else R z
  have cross (x y : V) (ha : x ∈ S) (hb : y ∉ S) (h : G.Adj x y) :
      Disjoint (L x) (L y) := by
    simp only [L,ha,ite_true,hb,ite_false]
    rcases he x ha y hb h with c|c
    · have ee : (x,y) = p := dir_cut ha hb c
      rwa [← ee] at hp
    · have ee : (x,y) = q := dir_cut ha hb c
      rwa [← ee] at hq
  have size (x : V) : (L x).card = s := by unfold L R; split <;> simp [hx,hy]
  have sep (x y : V) (a : G.Adj x y) : Disjoint (L x) (L y) := by
    by_cases ha : x ∈ S <;> by_cases hb : y ∈ S
    · simpa only [L,ha,hb,ite_true] using hX x ha y hb a
    · exact cross _ _ ha hb a
    · exact (cross _ _ hb ha a.symm).symm
    · simp only [L,ha,hb,ite_false,R]
      exact (disjoint_map _).mpr (hY x (mem_compl.mpr ha) y (mem_compl.mpr hb) a)
  have h : HasFold G s (3*s) := ⟨Ω,t,by omega,⟨⟨L,size,fun x y => sep x y⟩⟩⟩
  exact (h.ratio h₃).trans_eq (by push_cast; field_simp)

end FracDenom.Theta
