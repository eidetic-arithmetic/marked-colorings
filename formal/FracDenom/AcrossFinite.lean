/-
Keep the excess coordinate on the full vertex set and then
coarsen the words along the marking map.
-/
import FracDenom.Across

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Sample

variable {M V Ω : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype Ω] [DecidableEq Ω] {s p k : ℕ} {G : SimpleGraph V} (a : M → V)

def coarsen : Sample V →+ Record M where
  toFun x := (grade x,fun b => ∑ w ∈ univ.filter (fun w : Word V => w ∘ a = b), col x w)
  map_zero' := Prod.ext rfl (by funext; simp [col])
  map_add' x y := Prod.ext rfl (by funext; simp [col,sum_add_distrib])

omit [DecidableEq M] in
theorem project {x : Sample V} {X : V → Finset Ω} (he : col x = data X) :
    coarsen a x = (grade x, data (X ∘ a)) := by
  refine Prod.ext rfl (funext fun b => ?_)
  change (∑ w ∈ univ.filter (fun w : Word V => w ∘ a = b), col x w) = _
  have e (w : Word V) : (if w ∘ a = b then data X w else 0) =
      ∑ o ∈ univ.filter (fun o => membership X o = w),
        (if membership (X ∘ a) o = b then 1 else 0 : ℕ) := by
    rw [show data X w = ∑ _o ∈ univ.filter (fun o => membership X o = w), (1:ℕ)
      from by simp [data,hist],Finset.ite_sum_zero]
    exact sum_congr rfl fun o ho => by rw [← (mem_filter.mp ho).2]; rfl
  rw [he,sum_filter]
  simp_rw [e]
  rw [sum_fiberwise,← card_filter]
  rfl

def independent (G : SimpleGraph V) (w : Word V) :=
  ∀ ⦃i j⦄, G.Adj i j → w i → ¬w j

omit [DecidableEq V] in
theorem present (X : V → Finset Ω) (o : Ω) : data X (membership X o) ≠ 0 :=
  Nat.ne_of_gt (card_pos.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

theorem image (hk : 0 < k) (hl : (p:ℝ)/k ≤ fracChromaticNumber G) :
    (space p k (independent G)).map (coarsen a) = laws G a := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hz : Good p k (independent G) x := hx
    obtain ⟨X,hX,he⟩ := lists hz
    rw [project a he.symm,named]
    refine ⟨⟨X,hX,?_⟩,fun _ => rfl⟩
    intro i j e
    refine disjoint_left.mpr fun o hi hj => ?_
    have ha := hz.allow (membership X o) (by rw [← he]; exact present X o)
    exact ha e (by simpa [membership]) (by simpa [membership])
  · intro hz
    have he := (allowed hk hl hz).lower
    obtain ⟨Ω,i,j,f,hn,hf⟩ := mem.mp hz
    rw [← hn] at he
    have hS (o : Ω) : independent G (membership f.colors o) := by
      intro u v e
      simp only [membership,decide_eq_true_eq]
      exact fun hu hv => disjoint_left.mp (f.separate e) hu hv
    refine ⟨_,encode f.colors f.size he hS,?_⟩
    rw [project a (X := f.colors) rfl,← data_of_fold,hf]
    rfl

theorem finite (hk : 0 < k) (hl : (p:ℝ)/k ≤ fracChromaticNumber G) :
    Input p k (laws G a) := by
  refine ⟨?_,fun _ he => allowed hk hl he⟩
  rw [← image a hk hl]
  exact Sample.finite.map _

end FracDenom.Tables.Across
