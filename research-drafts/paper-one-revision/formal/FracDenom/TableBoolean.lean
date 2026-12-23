/-
Any independent monotone Boolean functions of the same set
of optional edges, one function for each positive fold up to L.
-/
import FracDenom.TablePrices

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Critical Diagram

variable {I J V : Type} {p L : ℕ}

noncomputable def bit (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

theorem bit_of (P : Prop) [Decidable P] : bit P = if P then 1 else 0 := by
  by_cases h : P <;> simp [bit,h]

def accepts (f : ℕ → ℕ) (b : ℕ → Finset J → Prop) : Policy f Empty J :=
  fun A s _ => ¬ b s A

theorem accepts_iff (f : ℕ → ℕ) (b : ℕ → Finset J → Prop) (E : Finset ℕ) :
    Coherent E (accepts f b) ↔ ∀ s ∈ E, Monotone (b s) := by
  refine ⟨fun h s hs A B he ha => ?_,fun h s hs => ⟨fun _ _ e _ => e,?_⟩⟩
  · by_contra hn
    exact (h s hs).2 he Empty.elim hn ha
  exact fun _ _ he _ hn ha => hn (h s hs he ha)

def Scores [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : J → V × V)
    (p L : ℕ) (b : ℕ → Finset J → Prop) :=
  ∀ A, fracChromaticNumber (Diagram.select G e A) = rate p L ∧
    (∀ s, TightFold (Diagram.select G e A) s ↔ p ∣ s) ∧
    ∀ s, foldPrice (Diagram.select G e A) s = budget p L s + bit (s ∈ Icc 1 L ∧ b s A)

theorem scores [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : Empty → V} {e : J → V × V}
    {b : ℕ → Finset J → Prop} (h : Large p L)
    (k : ∀ A, Report (Diagram.select G e A) a (budget p L) (Icc 1 L) (accepts _ b A)) :
    Scores G e p L b := by
  classical
  intro A
  obtain ⟨h₁,h₂⟩ := (k A).fraction h
  refine ⟨h₁,h₂,fun s => ?_⟩
  rw [bit_of]
  apply (k A).price h.basis
  exact and_congr_right fun _ => ⟨fun hb _ hn => hn hb,
    fun u => by_contra fun hn => u Empty.elim hn⟩

theorem boolean [Fintype J] (h : Large p L) (b : ℕ → Finset J → Prop)
    (hb : ∀ s ∈ Icc 1 L, Monotone (b s)) :
    ∃ d C B : ℕ, 0 < C ∧ 2 ≤ B ∧ ∀ N ≥ C,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (e : J → V × V),
      Fintype.card V = N ∧ G.Connected ∧ Optional G e ∧
      (∀ i j, i ≠ j → Girth.Far G (Nat.log B (N/C)+2) (endpoint e i) (endpoint e j)) ∧
      (∀ A, DegLE (Diagram.select G e A) d ∧
        (Nat.log B (N/C)+2:ℕ) ≤ (Diagram.select G e A).egirth) ∧ Scores G e p L b := by
  classical
  obtain ⟨d,C,B,hc,hB,u⟩ := (matching h (accepts _ b)).mpr ((accepts_iff ..).mpr hb)
  refine ⟨d+1,C,B,hc,hB,fun N hN => ?_⟩
  obtain ⟨V,i,G,a,hV,ha⟩ := u N hN
  refine ⟨V,i,inferInstance,G,keys a,hV,ha.base.connected,ha.optional,?_,
    fun A => ⟨(ha.geometry A).degree,(ha.geometry A).girth⟩,scores h ha.report⟩
  have he : endpoint (keys a) = a ∘ Sum.inr := by
    funext z
    rcases z with ⟨j,_|_⟩ <;> rfl
  rw [he]
  exact (ha.base.thin Sum.inr_injective).far

end FracDenom.Interpolation
