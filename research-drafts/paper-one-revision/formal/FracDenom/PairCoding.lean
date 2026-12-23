/-
An injective additive change of coordinates lifts generators
without increasing their degrees. Preserve the original names
when passing between raw counts and the table predicate.
-/
import FracDenom.PairBound

open SimpleGraph
namespace FracDenom.PairTable

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {m z t : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem named (G : SimpleGraph V) (a b : V) : Named G a b (entry G a b) := by
  intro Ω _ _ s m hn hs X Y
  constructor
  · rintro ⟨F,p,q⟩
    exact entry.of_fold F hs hn (by rw [Fold.joint,p,q]; rfl)
  subst s
  rintro ⟨F,e⟩
  obtain ⟨u,p,q⟩ := PairSets.transport ((Fintype.card_fin _).trans hn.symm)
    (F.size a) (F.size b) X.property Y.property e
  exact ⟨F.rename u.toEmbedding,p,q⟩

theorem live (a b : V) (p : fracChromaticNumber G = 8/3) :
    ∃ m z, 0 < m ∧ entry G a b m z := by
  obtain ⟨s,h,l,_⟩ := small_tight_fold G
  obtain ⟨m,rfl⟩ := Petal.divides p l
  obtain ⟨n,g,t⟩ := l
  have e : n = 8*m := by
    have u : (n:ℝ) = ↑(8*m:ℕ) := by rw [t,p]; push_cast; ring
    exact_mod_cast u
  obtain ⟨z,_,v⟩ := (Named.available (named G a b)).mp (e ▸ g)
  exact ⟨m,z,by omega,v⟩

theorem lift {A : Type} [AddCommMonoid A] {F : A →+ ℕ × ℕ} (i : Function.Injective F)
    (p : fracChromaticNumber G = 8/3) (w : TreewidthLE (G ⊔ edge a b) t)
    (l : ∀ m z, entry G a b m z → ∃ x, F x = (m,z)) :
    AddSubmonoid.closure (F ⁻¹' basic G a b t) = (monoid G a b).comap F := by
  let U := AddSubmonoid.closure (F ⁻¹' basic G a b t)
  have h : monoid G a b ≤ U.map F := by
    rw [← generated p w]
    apply AddSubmonoid.closure_le.mpr
    rintro ⟨m,z⟩ ⟨g,e⟩
    obtain ⟨x,hx⟩ := l m z g
    refine AddSubmonoid.mem_map.mpr ⟨x,AddSubmonoid.subset_closure ?_,hx⟩
    rw [Set.mem_preimage,hx]
    exact ⟨g,e⟩
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun x u => u.1) ?_
  intro x hx
  obtain ⟨y,hy,e⟩ := AddSubmonoid.mem_map.mp (h (show F x ∈ monoid G a b from hx))
  exact i e ▸ hy

end FracDenom.PairTable
