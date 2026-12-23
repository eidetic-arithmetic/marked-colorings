/-
There are no more restrictions on two-mark records in the
plane at width three than on an arbitrary finite graph, at
this price. This includes every integer hole in the cone.
-/
import FracDenom.WideGraph
import FracDenom.PairCoding

open SimpleGraph
namespace FracDenom.Wide
open PairTable

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {S : M}

theorem necessary (p : fracChromaticNumber G = 8/3) (a b : V) :
    monoid G a b ≠ ⊥ ∧ Valid (monoid G a b) ∧ AddSubmonoid.FG (monoid G a b) := by
  refine ⟨?_,fun u f => (show entry G a b u.1 u.2 from f).cap,fg p a b⟩
  obtain ⟨m,z,h,g⟩ := PairTable.live a b p
  intro e
  change (m,z) ∈ monoid G a b at g
  rw [e,AddSubmonoid.mem_bot] at g
  exact h.ne' (congrArg Prod.fst g)

theorem classify (S : M) :
    (∃ (N : ℕ) (G : SimpleGraph (Fin N)) (a b : Fin N),
      Shows G a b (rows S) ∧ monoid G a b = S) ↔ S ≠ ⊥ ∧ Valid S ∧ AddSubmonoid.FG S := by
  refine ⟨?_,fun ⟨l,v,g⟩ => universal l v g⟩
  rintro ⟨N,G,a,b,h,rfl⟩
  exact necessary h.price a b

theorem transfer (p : fracChromaticNumber G = 8/3) (a b : V) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)) (c d : Fin N),
      Shows H c d (entry G a b) ∧ monoid H c d = monoid G a b := by
  exact (classify _).mpr (necessary p a b)

end FracDenom.Wide
