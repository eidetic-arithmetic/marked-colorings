/-
Every pattern on the rectangle can coexist with one prescribed
set of tight folds and one prescribed real interval. All
answers outside the rectangle can be fixed in advance.
-/
import FracDenom.ShapeField

open SimpleGraph Finset
namespace FracDenom.Shape
open PairTable Balance

variable {w L N m z : ℕ} {T : Finset (ℕ × ℕ)}

theorem away {u : ℕ × ℕ} (t : T ⊆ box L) (g : u ∉ box L) :
    u ∈ field L T ↔ u ∈ field L ∅ := by
  obtain ⟨m,z⟩ := u
  have v : (m,z) ∉ T := fun h => g (t h)
  simp only [field_iff,v,notMem_empty]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}

theorem endpoints (h : Shows G a b (Wide.rows (field L T))) :
    {z | Mass G a b (8/3) z} = Set.Icc (0:ℝ) 1 := by
  apply Set.Subset.antisymm
  · rw [h.mass]
    apply convexHull_min _ (convex_Icc _ _)
    rintro z ⟨m,z,p,l,_,rfl⟩
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast l)⟩
  have u := ((PairTable.Named.iff h.names (m := L+1) (z := 0)).mpr
    ⟨by omega,field_iff.mpr (by omega)⟩).mass (by omega)
  have v := ((PairTable.Named.iff h.names (m := L+1) (z := 3*(L+1))).mpr
    ⟨le_rfl,field_iff.mpr (by omega)⟩).mass (by omega)
  rw [Nat.cast_zero,zero_div] at u
  rw [Nat.cast_mul,Nat.cast_ofNat,div_self (by positivity)] at v
  exact fun _ f => u.between v f.1 f.2

theorem orders (h : Shows G a b (Wide.rows (field L T))) (s : ℕ) :
    TightFold G s ↔ s = 0 ∨ 3 ∣ s ∧ 3*L < s := by
  rw [h.orders]
  constructor
  · rintro ⟨m,rfl,z,_,g⟩
    have := field_iff.mp g
    omega
  rintro (rfl|⟨⟨m,rfl⟩,p⟩)
  · exact ⟨0,rfl,0,le_rfl,AddSubmonoid.zero_mem _⟩
  exact ⟨m,rfl,0,by omega,field_iff.mpr (by omega)⟩

def displays (L : ℕ) (T : Finset (ℕ × ℕ)) (N : ℕ) :=
  ∃ (G : SimpleGraph (Fin N)) (a b : Fin N),
    Shows G a b (Wide.rows (field L T)) ∧
    {z | Mass G a b (8/3) z} = Set.Icc (0:ℝ) 1 ∧
    (∀ s, TightFold G s ↔ s = 0 ∨ 3 ∣ s ∧ 3*L < s) ∧
    (∀ u ∈ box L, entry G a b u.1 u.2 ↔ u ∈ T) ∧
    (∀ u ∉ box L, entry G a b u.1 u.2 ↔ u ∈ field L ∅)

theorem window (t : T ⊆ box L) (h : 63+175*(155+Wide.work (sample L T)) ≤ N) :
    displays L T N := by
  obtain ⟨G,a,b,g,z,_⟩ := Wide.graph (field_ne L T) (field_valid L T) (sample_all L T) h
  have f (u : ℕ × ℕ) : entry G a b u.1 u.2 ↔ u ∈ field L T := by rw [← z]; rfl
  exact ⟨G,a,b,g,endpoints g,orders g,fun u i => (f u).trans (field_box i),
    fun u i => (f u).trans (away t i)⟩

theorem independent (e : (2*w+6)*N+1 < 3*L^2) :
    ∃ T ⊆ box L, ¬ Fits T L w N ∧ ∃ n₀, ∀ n ≥ n₀, displays L T n := by
  obtain ⟨T,t,b⟩ := all_bits e
  exact ⟨T,t,b,_,fun _ h => window t h⟩

end FracDenom.Shape
