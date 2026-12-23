/-
A copy of the first mark forces its marginal mass to be one.
The second mark and the inserted vertex are available for an
independent overlap constraint.
-/
import FracDenom.BalanceFinite

noncomputable section
open Finset
namespace FracDenom.Balance

variable {scl : ℕ}
open Excess Halves

variable {B C D : Board} {E : Tasks} {x y z w p q : Point} {f : Face x y z} {n : ℕ}

def rim (scl : ℕ) (x y z w : Point) : Tasks :=
  [⟨x,z,some (.low (3*scl))⟩,⟨x,y,none⟩,⟨x,z,none⟩,⟨y,z,none⟩] ++
    star x y z w

theorem rim_fits (h : Open B f) (a : Added B C f) : Fits scl C (rim scl x y z (center x y z)) := by
  apply Fits.append _ (a.star (scl := scl)).fits
  constructor
  intro r hr
  have xz := a.inc.keep (h.holds (.inl rfl) (.inr (.inr rfl)))
  have xy := a.inc.keep (h.holds (.inl rfl) (.inr (.inl rfl)))
  have yz := a.inc.keep (h.holds (.inr (.inl rfl)) (.inr (.inr rfl)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨by simp [Request.limit,Test.cost],f.turn.ne,xz⟩
  · exact ⟨by simp [Request.limit],f.ne,xy⟩
  · exact ⟨by simp [Request.limit],f.turn.ne,xz⟩
  exact ⟨by simp [Request.limit],f.swap.turn.ne,yz⟩

theorem rim_full (g : ∀ ⦃p q⦄, B.D.Holds p q → corner x y z p ∧ corner x y z q)
    (a : Added B C f) (h : C.D.Holds p q) (e : p ≠ q) :
    Connects (rim scl x y z (center x y z)) p q := by
  rw [rim,connects_append]
  rcases (a.star (scl := scl)).edges h e with t|t
  · left
    obtain ⟨u,v⟩ := g t
    simp only [Connects,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
      Request.joins]
    rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;> first | contradiction | simp
  exact .inr t

theorem load_length (E : Tasks) (p : Point) : load E p ≤ E.length := by
  induction E with
  | nil => exact le_rfl
  | cons r E ih =>
    rw [load_cons,List.length_cons]
    have := r.use_le p
    omega

theorem Allow.four (h : Allow B E x y z 4 4 4) (f : Face x y z) (hp : p ∈ B.pts) :
    load E p ≤ 4 := by
  have g := h.old p hp
  have e := f.ne
  have d := f.turn.ne
  have c := f.swap.turn.ne
  unfold fee at g
  split_ifs at g <;> grind

theorem rim_complete (ho : Open B f)
    (g : ∀ ⦃p q⦄, B.D.Holds p q → corner x y z p ∧ corner x y z q)
    (a : Added B C f) (b : Built scl C D E n) (h : Allow C E x y (center x y z) 4 4 4) :
    Complete scl D (rim scl x y z (center x y z) ++ E) := by
  have hf := rim_fits (scl := scl) ho a
  refine ⟨(hf.grow b.inc).append b.fits,?_,?_⟩
  · intro p q hpq e
    rw [connects_append]
    exact (b.edges hpq e).imp_left fun v => rim_full g a v e
  intro p
  rw [load_append]
  by_cases hp : p ∈ C.pts
  · have hh : load (rim scl x y z (center x y z)) p ≤ 7 := load_length _ _
    have := h.four f.one hp
    omega
  rw [hf.outside hp,zero_add]
  exact h.new p hp

variable {Ω : Type} [DecidableEq Ω] {k m : ℕ} {F : Point → State Ω k}

theorem rim_read (hk : k = (3*scl)*m) (h : Reads (rim scl x y z w) false m F) :
    F x = F z := by
  have a : (3*scl)*m ≤ meet (F x) (F z) :=
    h ⟨x,z,some (.low (3*scl))⟩ (by simp [rim]) _ rfl
  exact same (hk.trans_le a)

theorem rim_fill (hk : k = (3*scl)*m) (ha : F x = F z) :
    Reads (rim scl x y z w) true m F := by
  intro r hr s hs
  simp only [rim,star,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases hs
  change (3*scl)*m = meet (F x) (F z)
  simp [ha,meet,(F z).property,hk]

end FracDenom.Balance
