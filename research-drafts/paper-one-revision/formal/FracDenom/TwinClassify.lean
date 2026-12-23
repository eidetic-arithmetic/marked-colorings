/-
Middle-third records, with their generators in both directions.
No assumptions on the graph are needed in the necessity argument
apart from finiteness and the price.
-/
import FracDenom.PairCoding
import FracDenom.TwinGraph

open SimpleGraph
namespace FracDenom.Twin
open PairTable

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {t : ℕ} {S : M}

def code : (ℕ × ℕ) →+ ℕ × ℕ where
  toFun x := (x.1+x.2,x.1+2*x.2)
  map_zero' := rfl
  map_add' u v := by ext <;> simp <;> omega

theorem code_inj : Function.Injective code := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change (x+y,x+2*y) = (u+v,u+2*v) at h
  simp only [Prod.mk.injEq] at h ⊢
  omega

def Middle (D : Table) := ∀ m z, D m z → m ≤ z ∧ z ≤ 2*m

theorem pre (D : Table) (e : Middle D) (m z : ℕ) (g : D m z) : ∃ u, code u = (m,z) := by
  have h := e m z g
  exact ⟨(2*m-z,z-m),Prod.ext (show 2*m-z+(z-m) = m by omega)
    (show 2*m-z+2*(z-m) = z by omega)⟩

theorem permit_iff (S : M) (m z : ℕ) : Permit S m z ↔ ∃ u ∈ S, code u = (m,z) := by
  constructor
  · rintro ⟨x,y,h,s,e⟩
    exact ⟨(x,y),h,Prod.ext s (show x+2*y = z by omega)⟩
  rintro ⟨⟨x,y⟩,h,e⟩
  change (x+y,x+2*y) = (m,z) at e
  simp only [Prod.mk.injEq] at e
  exact ⟨x,y,h,e.1,by omega⟩

theorem permit_unique {R : M} (e : Permit S = Permit R) : S = R := by
  have h (u) (T : M) : u ∈ T ↔ Permit T (code u).1 (code u).2 := by
    rw [permit_iff]
    exact ⟨fun g => ⟨u,g,rfl⟩,fun ⟨v,g,f⟩ => code_inj f ▸ g⟩
  ext u
  rw [h u S,e,← h u R]

theorem necessary (p : fracChromaticNumber G = 8/3) (w : TreewidthLE (G ⊔ edge a b) t)
    (e : Middle (entry G a b)) :
    ∃ T : Finset (ℕ × ℕ), (∀ u ∈ T, 3*(u.1+u.2) ≤ Tree.size t (Fintype.card V)) ∧
      AddSubmonoid.closure (T : Set (ℕ × ℕ)) ≠ ⊥ ∧
      entry G a b = Permit (AddSubmonoid.closure (T : Set (ℕ × ℕ))) := by
  have h := (finite_basic G a b t).preimage (f := code) code_inj.injOn
  refine ⟨h.toFinset,fun u v => (h.mem_toFinset.mp v).2,?_⟩
  rw [h.coe_toFinset,PairTable.lift code_inj p w (pre _ e)]
  constructor
  · intro g
    obtain ⟨m,z,l,r⟩ := PairTable.live a b p
    obtain ⟨u,f⟩ := pre _ e m z r
    have x : u ∈ (monoid G a b).comap code := by
      rw [AddSubmonoid.mem_comap,f]; exact r
    rw [g,AddSubmonoid.mem_bot] at x
    rw [x,map_zero] at f
    exact l.ne (congrArg Prod.fst f)
  funext m z
  apply propext
  rw [permit_iff]
  constructor
  · intro g
    obtain ⟨u,f⟩ := pre _ e m z g
    exact ⟨u,by rw [AddSubmonoid.mem_comap,f]; exact g,f⟩
  rintro ⟨u,v,f⟩
  rw [AddSubmonoid.mem_comap,f] at v
  exact v

theorem classify (S : M) :
    (∃ (N : ℕ) (G : SimpleGraph (Fin N)) (a b : Fin N), Shows G a b (Permit S)) ↔
      S ≠ ⊥ ∧ AddSubmonoid.FG S := by
  refine ⟨?_,fun ⟨l,g⟩ => universal l g⟩
  rintro ⟨N,G,a,b,h⟩
  have d : entry G a b = Permit S := by
    funext m z
    apply propext
    rw [PairTable.Named.iff h.names]
    exact ⟨And.right,fun g => ⟨g.cap.2.trans (by omega),g⟩⟩
  obtain ⟨T,_,l,e⟩ := necessary h.price h.width (by rw [d]; exact fun _ _ g => g.cap)
  rw [permit_unique (d.symm.trans e)]
  exact ⟨l,(AddSubmonoid.fg_iff _).mpr ⟨_,rfl,T.finite_toSet⟩⟩

end FracDenom.Twin
