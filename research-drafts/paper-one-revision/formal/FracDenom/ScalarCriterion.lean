/-
Universality at a prescribed schedule is equivalent to a set of
tests for scalar prices. The scalar witnesses do not have to be
related, marked, sparse, or connected.
-/
import FracDenom.ScalarSignal
import FracDenom.TableBoolean

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing Diagram

def Universal (f : ℕ → ℕ) (E : Finset ℕ) :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (R : Policy f I J),
    Realizes f E R ↔ Coherent E R

def Scalar (f : ℕ → ℕ) (E : Finset ℕ) :=
  Price f ∧ ∀ t ∈ E, Price (bump f t)

variable {f : ℕ → ℕ} {E : Finset ℕ}

theorem Scalar.universal (h : Scalar f E) (hl : ∀ s, 3*s ≤ f s) : Universal f E := by
  have hb := basis_of_price h.1 hl
  exact fun _ _ _ _ R => of_rich hb (fun t ht => rich_of_price hb (h.2 t ht)) R

theorem Universal.some (h : Universal f E) (S : Finset ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : Empty → V),
      Report G a f E (fun s _ => s ∉ S) := by
  have hu := (h Empty Empty (accepts f (fun s _ => s ∈ S))).mpr
    ((accepts_iff ..).mpr (fun _ _ _ _ _ e => e))
  obtain ⟨_,C,_,_,_,k⟩ := hu
  obtain ⟨V,i,G,a,_,ha⟩ := k C le_rfl
  exact ⟨_,i,_,_,ha.report ∅⟩

theorem Universal.price (h : Universal f E) : Price f := by
  obtain ⟨V,i,G,a,k⟩ := h.some ∅
  refine ⟨V,i,G,fun s => le_antisymm ?_ (k.floor (foldPrice.has G s))⟩
  exact ((k.fits s).mpr ⟨Empty.elim,fun _ => notMem_empty _⟩).bound

theorem Universal.many (h : Universal f E) (hl : ∀ s, 3*s ≤ f s) (S : Finset ℕ) (hs : S ⊆ E) :
    Price (fun s => f s + if s ∈ S then 1 else 0) := by
  obtain ⟨V,i,G,a,k⟩ := h.some S
  refine ⟨V,i,G,fun s => k.price (basis_of_price h.price hl) s ?_⟩
  exact ⟨fun he => ⟨hs he,fun _ hn => hn he⟩,
    fun e => by_contra fun hn => e.2 Empty.elim hn⟩

theorem Universal.scalar (h : Universal f E) (hl : ∀ s, 3*s ≤ f s) : Scalar f E := by
  refine ⟨h.price,fun t ht => ?_⟩
  simpa [show bump f t = (fun s => f s + if s = t then 1 else 0) from rfl] using h.many hl {t} (singleton_subset_iff.mpr ht)

theorem universal_iff (hl : ∀ s, 3*s ≤ f s) (E : Finset ℕ) :
    Universal f E ↔ Scalar f E :=
  ⟨fun h => h.scalar hl,fun h => h.universal hl⟩

theorem scalar_iff (hl : ∀ s, 3*s ≤ f s) (E : Finset ℕ) :
    Scalar f E ↔ ∀ S ⊆ E, Price (fun s => f s + if s ∈ S then 1 else 0) := by
  refine ⟨fun h => (h.universal hl).many hl,fun h => ⟨?_,?_⟩⟩
  · simpa using h ∅ (empty_subset _)
  exact fun t ht => by simpa [show bump f t = (fun s => f s + if s = t then 1 else 0) from rfl] using h {t} (singleton_subset_iff.mpr ht)

end FracDenom.Interpolation
