/-
One interval is visible. The other intervals determine only
which folds can occur and leave the visible real slice unchanged.
-/
import FracDenom.CeilNamed

open SimpleGraph
namespace FracDenom.Rounded
open Balance PlanarEmbed PlanarTileGrid Theta

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b c w : V} {s m N : ℕ} {D : Band} {L : List Band}

theorem Exact.orders (h : Exact G a b D L) (hp : fracChromaticNumber G = 8/3) (s : ℕ) :
    TightFold G s ↔ ∃ m, s = 3*m ∧ Fits (D :: L) m := by
  constructor
  · intro g
    obtain ⟨m,rfl⟩ := Petal.divides hp g
    obtain ⟨n,f,e⟩ := g
    have he : (n:ℝ) = ↑(8*m : ℕ) := by rw [e,hp]; push_cast; ring
    have : n = 8*m := by exact_mod_cast he
    exact ⟨m,rfl,h.available.mp (this ▸ f)⟩
  rintro ⟨m,rfl,g⟩
  exact ⟨8*m,h.available.mpr g,by rw [hp]; push_cast; ring⟩

structure Window (G : SimpleGraph V) (a b : V) (D : Band) (L : List Band) : Prop where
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
  exact : Exact G a b D L
  orders : ∀ s, TightFold G s ↔ ∃ m, s = 3*m ∧ Fits (D :: L) m

theorem Window.both (h : Window G a b D L) :
    IsPlanar G ∧ TwoConnected G ∧ DegLE G 78 ∧ TreewidthLE G 3 ∧ ¬ TreewidthLE G 2 ∧
    IsPlanar (G ⊔ edge a b) ∧ TwoConnected (G ⊔ edge a b) ∧ DegLE (G ⊔ edge a b) 78 ∧
    TreewidthLE (G ⊔ edge a b) 3 ∧ ¬ TreewidthLE (G ⊔ edge a b) 2 :=
  ⟨isPlanar_mono le_sup_left h.plane,h.full,DegLE.mono le_sup_left h.degree,
    h.width.mono le_sup_left,h.not_two,h.plane,h.joined,h.degree,h.width,
    fun g => h.not_two (g.mono le_sup_left)⟩

theorem window_of_host (h : Host 1 (showBand D L) G a b c w) : Window G a b D L := by
  obtain ⟨u,hu,fu⟩ := common L
  have g : Exact G a b D L := named h.lists
  have j : Named G a b (8*(D.q*u)) (3*(D.q*u)) (D.x*u) (D.y*u) := g.common_named fu
  have hq := D.pos
  have hk : 0 < 3*(D.q*u) := by positivity
  have hl := Nat.mul_le_mul_right u D.sorted
  have hv := Nat.mul_le_mul_right u D.bound
  rw [mul_assoc] at hv
  have f := j.available (by omega) hl hv
  obtain ⟨ha,hb⟩ := both h.lists (D.q*u)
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

theorem realize (D : Band) (L : List Band) (h : cost (D :: L) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Window G a b D L := by
  obtain ⟨G,a,b,c,w,r⟩ := installed D L h
  exact ⟨G,a,b,window_of_host r⟩

end FracDenom.Rounded
