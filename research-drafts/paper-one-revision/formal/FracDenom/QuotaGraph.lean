/-
Any test admitting all multiples of one positive scale can
be installed with an arbitrary visible rational interval.
-/
import FracDenom.QuotaNamed

open SimpleGraph
namespace FracDenom.Quota
open Balance PlanarEmbed PlanarTileGrid Theta Rounded

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b c w : V} {s m n N : ℕ} {D : Band} {A : Scales}

def Live (A : Scales) := ∃ u, 0 < u ∧ ∀ j, A (u*j)

theorem NamedAt.orders (h : NamedAt G a b D A) (hp : fracChromaticNumber G = 8/3) (s : ℕ) :
    TightFold G s ↔ ∃ m, s = 3*m ∧ D.fits m ∧ A m := by
  constructor
  · intro g
    obtain ⟨m,rfl⟩ := Petal.divides hp g
    obtain ⟨n,f,e⟩ := g
    have he : (n:ℝ) = ↑(8*m : ℕ) := by rw [e,hp]; push_cast; ring
    have : n = 8*m := by exact_mod_cast he
    exact ⟨m,rfl,h.available.mp (this ▸ f)⟩
  rintro ⟨m,rfl,g⟩
  exact ⟨8*m,h.available.mpr g,by rw [hp]; push_cast; ring⟩

structure Display (G : SimpleGraph V) (a b : V) (D : Band) (A : Scales) : Prop where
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
  mass : ∀ z, Mass G a b (8/3) z ↔
    (D.x:ℝ)/(3*D.q) ≤ z ∧ z ≤ (D.y:ℝ)/(3*D.q)
  exact : NamedAt G a b D A
  orders : ∀ s, TightFold G s ↔ ∃ m, s = 3*m ∧ D.fits m ∧ A m

theorem Display.both (h : Display G a b D A) :
    IsPlanar G ∧ TwoConnected G ∧ DegLE G 78 ∧ TreewidthLE G 3 ∧ ¬ TreewidthLE G 2 ∧
    IsPlanar (G ⊔ edge a b) ∧ TwoConnected (G ⊔ edge a b) ∧ DegLE (G ⊔ edge a b) 78 ∧
    TreewidthLE (G ⊔ edge a b) 3 ∧ ¬ TreewidthLE (G ⊔ edge a b) 2 :=
  ⟨isPlanar_mono le_sup_left h.plane,h.full,DegLE.mono le_sup_left h.degree,
    h.width.mono le_sup_left,h.not_two,h.plane,h.joined,h.degree,h.width,
    fun g => h.not_two (g.mono le_sup_left)⟩

theorem of_host (ha : Live A) (h : Host 1 (present D A) G a b c w) : Display G a b D A := by
  obtain ⟨u,hu,fu⟩ := ha
  have g : NamedAt G a b D A := check_named h.lists
  have j : Named G a b (8*(D.q*u)) (3*(D.q*u)) (D.x*u) (D.y*u) := g.common_named fu
  have hq := D.pos
  have hk : 0 < 3*(D.q*u) := by positivity
  have hl := Nat.mul_le_mul_right u D.sorted
  have hv := Nat.mul_le_mul_right u D.bound
  rw [mul_assoc] at hv
  have f := j.available (by omega) hl hv
  obtain ⟨ha,hb⟩ := copies h.lists (D.q*u)
  have hp := ha.price h.copy hk hk f
  have eq : ((8*(D.q*u):ℕ):ℝ)/(3*(D.q*u):ℕ) = 8/3 := by push_cast; field_simp
  have ht : ∀ f : FracColoring G, f.weight = ((8*(D.q*u):ℕ):ℝ)/(3*(D.q*u):ℕ) →
      f.TightAt a ∧ f.TightAt b :=
    fun f hh => ⟨ha.tight h.copy hk hk f hh,hb.tight h.other hk hk f hh⟩
  refine ⟨h.first,h.missing,h.plane,h.width,Dyad.width_gap (by omega) (by omega) f hp,
    h.degree,h.full,h.joined,hp.trans eq,fun f e => ht f (e.trans eq.symm),?_,
    g,g.orders (hp.trans eq)⟩
  intro z
  rw [← eq,j.real hk (by omega) hl hv ht]
  push_cast
  rw [← mul_assoc (3:ℝ),mul_div_mul_right _ _ (by positivity : (u:ℝ) ≠ 0),
    mul_div_mul_right _ _ (by positivity : (u:ℝ) ≠ 0)]

theorem install (D : Band) (g : Gate A n) (ha : Live A)
    (hn : 63+175*(62+180*D.bits+n) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Display G a b D A := by
  obtain ⟨G,a,b,c,w,r⟩ := (g.present D).host (N := N) (by
    simp [faceCost,unitFee]; omega)
  exact ⟨G,a,b,of_host ha r⟩

end FracDenom.Quota
