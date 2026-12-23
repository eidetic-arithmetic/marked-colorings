/-
A forced unit overlap can coexist with a tiny price increase.
One spare name through L bounds that increase by 1/L even when
the marked lists coincide in every optimum.
-/
import FracDenom.DialsGraph

open SimpleGraph Finset
namespace FracDenom.Dials
open Branch Base3
open Guard (Runs)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {v u L N d g : ℕ}

theorem ray_hit (u v : ℕ) : ∃ z, ray u v v z := ⟨u,1,mul_one _,mul_one _⟩

theorem ray_fold (u v s : ℕ) : (∃ z, ray u v s z) ↔ v ∣ s := by
  constructor
  · rintro ⟨z,t,h,-⟩; exact ⟨t,h.symm⟩
  · rintro ⟨t,rfl⟩; exact ⟨_,t,rfl,rfl⟩

variable (h : Runs G x y (ray u v) L d g)
include h

theorem fixed : Fixed G x y u v d g :=
  h.fixed (ray_hit ..) (by rintro _ _ ⟨t,rfl,rfl⟩; ring)

theorem both_tight (hu : 0 < u) (hv : 0 < v) (f : FracColoring G) (hf : f.weight = 3) :
    f.TightAt x ∧ f.TightAt y := by
  have he : FixedTrim.Forced G x y (3*v) v u := by
    intro t _ l
    have ht := (fixed h).count (by rw [Fintype.card_fin,mul_assoc]) l
    exact Nat.eq_of_mul_eq_mul_left hv (ht.trans (by ring))
  have hw : f.weight = (↑(3*v:ℕ):ℝ) / v := by rw [hf]; push_cast; field_simp
  exact ⟨he.tight h.distinct hv hu f hw,he.flip.tight h.distinct.symm hv hu f hw⟩

theorem prices (hv : 0 < v) (hl : v ≤ L) (s : ℕ) :
    foldPrice G s = if v ∣ s then 3*s else 3*s+1 := by
  classical
  rw [h.prices hv hl (ray_hit ..)]
  simp only [ray_fold]

theorem joined (hu : 0 < u) {s : ℕ} (hs : 0 < s) (hl : s ≤ L) :
    foldPrice (G ⊔ edge x y) s = 3*s+1 := by
  apply h.one hs hl
  rintro ⟨t,rfl,ht⟩
  have : t = 0 := (Nat.mul_eq_zero.mp ht).resolve_left hu.ne'
  simp [this] at hs

theorem edge_gain (hu : 0 < u) (hv : 0 < v) (hl : v ≤ L) :
    3 < fracChromaticNumber (G ⊔ edge x y) ∧
    fracChromaticNumber (G ⊔ edge x y) ≤ 3 + 1/(L:ℝ) ∧
    ∀ a : ℤ, ∀ b : ℕ, 0 < b → fracChromaticNumber (G ⊔ edge x y) = a/b → L ≤ b := by
  have hp := hv.trans_le hl
  have hr := ((fixed h).rise hv hu).1
  have hm : fracChromaticNumber (G ⊔ edge x y) ≤ 3 + 1/(L:ℝ) := by
    apply ((foldPrice.has (G ⊔ edge x y) L).ratio hp).trans_eq
    rw [joined h hu hp le_rfl]
    push_cast
    field_simp
  refine ⟨hr,hm,fun a b hb e => ?_⟩
  have hh := denom_ge (b := 3) (ε := 1/(L:ℝ)) (by exact_mod_cast hr) (by exact_mod_cast hm) hb e
  rw [one_div_mul_eq_div,one_le_div (by positivity : (0:ℝ) < L)] at hh
  exact_mod_cast hh

omit h in
theorem unit_overlap (L : ℕ) (hL : 0 < L) (hN : 9600000000*forcingSize L ≤ (N:ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ Runs G x y (ray 1 1) L 90901 (Guard.girth N) ∧
      fracChromaticNumber G = 3 ∧ (∀ s, foldPrice G s = 3*s) ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w {x} {y} = 1) ∧
      3 < fracChromaticNumber (G ⊔ edge x y) ∧
      fracChromaticNumber (G ⊔ edge x y) ≤ 3 + 1/(L:ℝ) ∧
      ∀ a : ℤ, ∀ b : ℕ, 0 < b → fracChromaticNumber (G ⊔ edge x y) = a/b → L ≤ b := by
  obtain ⟨V,i,j,G,x,y,hv,hh⟩ := graph (le_refl 1) one_pos hL hN
  refine ⟨V,i,j,G,x,y,hv,hh,(fixed hh).price one_pos,?_,?_,edge_gain hh one_pos one_pos hL⟩
  · intro s; simpa using prices hh one_pos hL s
  · intro f hf; simpa using (fixed hh).event one_pos f hf

end FracDenom.Dials
