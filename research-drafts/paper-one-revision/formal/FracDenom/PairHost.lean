/-
Refresh the faces, bound the degree, and force both marked
coverages throughout the real optimum face.
-/
import FracDenom.PairNamed

open SimpleGraph
namespace FracDenom.PairTable
open Balance PlanarEmbed PlanarTileGrid Theta

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b c w : V} {n N : ℕ} {D : Table}

structure Shows (G : SimpleGraph V) (a b : V) (D : Table) : Prop where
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
  names : PairTable.Named G a b D

theorem Shows.both (h : Shows G a b D) :
    IsPlanar G ∧ TwoConnected G ∧ DegLE G 78 ∧ TreewidthLE G 3 ∧ ¬ TreewidthLE G 2 ∧
    IsPlanar (G ⊔ edge a b) ∧ TwoConnected (G ⊔ edge a b) ∧ DegLE (G ⊔ edge a b) 78 ∧
    TreewidthLE (G ⊔ edge a b) 3 ∧ ¬ TreewidthLE (G ⊔ edge a b) 2 :=
  ⟨isPlanar_mono le_sup_left h.plane,h.full,DegLE.mono le_sup_left h.degree,
    h.width.mono le_sup_left,h.not_two,h.plane,h.joined,h.degree,h.width,
    fun g => h.not_two (g.mono le_sup_left)⟩

theorem Shows.orders (h : Shows G a b D) (s : ℕ) :
    TightFold G s ↔ ∃ m, s = 3*m ∧ ∃ z, z ≤ 3*m ∧ D m z := by
  constructor
  · intro g
    obtain ⟨m,rfl⟩ := Petal.divides h.price g
    obtain ⟨n,f,e⟩ := g
    have he : (n:ℝ) = ↑(8*m : ℕ) := by rw [e,h.price]; push_cast; ring
    have : n = 8*m := by exact_mod_cast he
    exact ⟨m,rfl,(PairTable.Named.available h.names).mp (this ▸ f)⟩
  rintro ⟨m,rfl,g⟩
  exact ⟨8*m,(PairTable.Named.available h.names).mpr g,by rw [h.price]; push_cast; ring⟩

def Live (D : Table) := ∃ m, 0 < m ∧ ∃ z, z ≤ 3*m ∧ D m z

theorem of_host (l : Live D) (h : Host 1 (front D) G a b c w) : Shows G a b D := by
  obtain ⟨m,hp,u⟩ := l
  have g : PairTable.Named G a b D := check_named h.lists
  have f := g.available.mpr u
  obtain ⟨ha,hb⟩ := copies h.lists m
  have hk : 0 < 3*m := by omega
  have hq := ha.price h.copy hk hk f
  have e : ((8*m:ℕ):ℝ)/(3*m:ℕ) = 8/3 := by push_cast; field_simp
  exact ⟨h.first,h.missing,h.plane,h.width,Dyad.width_gap (by omega) (by omega) f hq,
    h.degree,h.full,h.joined,hq.trans e,fun F t => ⟨ha.tight h.copy hk hk F (t.trans e.symm),
    hb.tight h.other hk hk F (t.trans e.symm)⟩,g⟩

theorem install (g : Petal.Sketch (front D) n) (l : Live D)
    (hn : 63+175*n ≤ N) : ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Shows G a b D := by
  obtain ⟨G,a,b,c,w,h⟩ := g.host (N := N) (by simp [faceCost,unitFee]; omega)
  exact ⟨G,a,b,of_host l h⟩

end FracDenom.PairTable
