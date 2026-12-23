/-
Every rational interval at the single price eight thirds. One may
choose the period independently, provided it is a multiple of 96
and both endpoints are counts at that fold.
-/
import FracDenom.BalancePeriod

open SimpleGraph
namespace FracDenom.Balance

open PlanarEmbed PlanarTileGrid Theta

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b c w : V}
    {d x y k t N : ℕ}

structure Realizes (G : SimpleGraph V) (a b : V) (k x y : ℕ) : Prop where
  ne : a ≠ b
  missing : ¬ G.Adj a b
  plane : IsPlanar (G ⊔ edge a b)
  width : TreewidthLE (G ⊔ edge a b) 3
  not_two : ¬ TreewidthLE G 2
  degree : DegLE (G ⊔ edge a b) 78
  full : TwoConnected G
  joined : TwoConnected (G ⊔ edge a b)
  price : fracChromaticNumber G = 8/3
  tight : ∀ f : FracColoring G, f.weight = 8/3 → f.TightAt a ∧ f.TightAt b
  mass : ∀ z, Mass G a b (8/3) z ↔ (x:ℝ)/k ≤ z ∧ z ≤ (y:ℝ)/k
  exact : Exact G a b k x y
  orders : ∀ s, TightFold G s ↔ k ∣ s
  first : FirstFold G k
  gcd : tightGcd G = k
  shifts : ∀ r, (∃ T v, Shifts (foldPrice G) T r v) ↔ k ∣ r

theorem Host.realizes {scl : ℕ} (h : Host scl (visible d x y) G a b c w)
    (hs : 0 < scl) (hd : 0 < d) (hx : x ≤ y) (hy : y ≤ (3*scl)*d) : Realizes G a b ((3*scl)*d) x y := by
  have hk : 0 < (3*scl)*d := by positivity
  have hn : 2*((3*scl)*d) ≤ (8*scl)*d := by rw [mul_assoc 3,mul_assoc 8]; omega
  have r : Named G a b ((8*scl)*d) ((3*scl)*d) x y := h.lists.named hs hd
  have hf := r.available hn hx hy
  obtain ⟨hu,hv⟩ := h.lists.pins
  have hp := hv.price h.other hk (by decide) hf
  have eq : (((8*scl)*d:ℕ):ℝ)/((3*scl)*d:ℕ) = 8/3 := by push_cast; field_simp
  have ht : ∀ f : FracColoring G, f.weight = (((8*scl)*d:ℕ):ℝ)/((3*scl)*d:ℕ) →
      f.TightAt a ∧ f.TightAt b :=
    fun f hh => ⟨hu.tight h.copy hk hk f hh,hv.tight h.other hk (by decide) f hh⟩
  have ho := orders hv h.other hk hf
  obtain ⟨hi,hg,hs⟩ := periods a hk ho
  have e₁ : (3*scl)*d = 3*(scl*d) := mul_assoc ..
  have e₂ : (8*scl)*d = 8*(scl*d) := mul_assoc ..
  refine ⟨h.first,h.missing,h.plane,h.width,Dyad.width_gap (by omega) (by omega) hf hp,
    h.degree,h.full,h.joined,hp.trans eq,fun f e => ht f (e.trans eq.symm),?_,
    r.exact hk (by omega) (hp.trans eq) ho,ho,hi,hg,hs⟩
  intro z
  rw [← eq]
  exact r.real hk hn hx hy ht z

theorem Realizes.both (h : Realizes G a b k x y) :
    IsPlanar G ∧ TwoConnected G ∧ DegLE G 78 ∧ TreewidthLE G 3 ∧ ¬ TreewidthLE G 2 ∧
    IsPlanar (G ⊔ edge a b) ∧ TwoConnected (G ⊔ edge a b) ∧ DegLE (G ⊔ edge a b) 78 ∧
    TreewidthLE (G ⊔ edge a b) 3 ∧ ¬ TreewidthLE (G ⊔ edge a b) 2 :=
  ⟨isPlanar_mono le_sup_left h.plane,h.full,DegLE.mono le_sup_left h.degree,
    h.width.mono le_sup_left,h.not_two,h.plane,h.joined,h.degree,h.width,
    fun g => h.not_two (g.mono le_sup_left)⟩

theorem window (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ y) (hy : y ≤ 96*d)
    (hn : 20000000+10000000*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Realizes G a b (96*d) x y := by
  obtain ⟨G,a,b,c,w,h⟩ := visible_host hd ht hx hy hn
  exact ⟨G,a,b,h.realizes (by decide) hd hx hy⟩

theorem rational (hd : 0 < d) (hx : x ≤ y) (hy : y ≤ d)
    (hn : 20000000+10000000*Nat.clog 2 d ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Realizes G a b (96*d) (96*x) (96*y) ∧
      ∀ z, Mass G a b (8/3) z ↔ (x:ℝ)/d ≤ z ∧ z ≤ (y:ℝ)/d := by
  obtain ⟨G,a,b,h⟩ := window hd (Nat.le_pow_clog (by decide : 1 < 2) d)
    (Nat.mul_le_mul_left 96 hx) (Nat.mul_le_mul_left 96 hy) hn
  refine ⟨G,a,b,h,fun z => ?_⟩
  rw [h.mass]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (96:ℝ) ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (96:ℝ) ≠ 0)]

theorem singleton (hd : 0 < d) (hx : x ≤ d)
    (hn : 20000000+10000000*Nat.clog 2 d ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Realizes G a b (96*d) (96*x) (96*x) ∧
      ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
        eventMass f.w {a} {b} = (x:ℝ)/d := by
  obtain ⟨G,a,b,h,t⟩ := rational hd (le_refl x) hx hn
  refine ⟨G,a,b,h,fun f e => ?_⟩
  obtain ⟨hu,hv⟩ := (t _).mp ⟨f,e.trans h.price,rfl⟩
  exact le_antisymm hv hu

end FracDenom.Balance
