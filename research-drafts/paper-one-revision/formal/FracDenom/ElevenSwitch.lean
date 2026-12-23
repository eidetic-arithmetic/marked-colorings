/-
A matching reads arbitrary monotone Boolean functions of the
same bits at different folds. The value at every setting equals
eleven and the tight folds are the same multiples.
-/
import FracDenom.ElevenAll
import FracDenom.TableProbeEdge

open SimpleGraph Finset
namespace FracDenom.Eleven
open Interpolation Diagram

variable {V J : Type} {p L : ℕ}

def Scores [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : J → V × V)
    (p L : ℕ) (b : ℕ → Finset J → Prop) :=
  ∀ A, fracChromaticNumber (Diagram.select G e A) = 11 ∧
    (∀ s, TightFold (Diagram.select G e A) s ↔ p ∣ s) ∧
    ∀ s, foldPrice (Diagram.select G e A) s = base p s + bit (s ∈ Icc 1 L ∧ b s A)

theorem scores [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : Empty → V} {e : J → V × V}
    {b : ℕ → Finset J → Prop} (h : Window p L)
    (k : ∀ A, Report (Diagram.select G e A) a (base p) (Icc 1 L) (accepts _ b A)) :
    Scores G e p L b := by
  classical
  intro A
  obtain ⟨h₁,h₂,_⟩ := value h (k A)
  refine ⟨h₁,h₂,fun s => ?_⟩
  rw [bit_of]
  apply (k A).price (basis (by have := h.wide; omega))
  exact and_congr_right fun _ => ⟨fun hb _ hn => hn hb,
    fun u => by_contra fun hn => u Empty.elim hn⟩

theorem boolean [Fintype J] (h : Window p L) (b : ℕ → Finset J → Prop)
    (hb : ∀ s ∈ Icc 1 L, Monotone (b s)) :
    ∃ d C B : ℕ, 0 < C ∧ 2 ≤ B ∧ ∀ N ≥ C,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (e : J → V × V),
      Fintype.card V = N ∧ G.Connected ∧ Optional G e ∧
      (∀ i j, i ≠ j → Girth.Far G (Nat.log B (N/C)+2) (endpoint e i) (endpoint e j)) ∧
      (∀ A, DegLE (Diagram.select G e A) d ∧
        (Nat.log B (N/C)+2:ℕ) ≤ (Diagram.select G e A).egirth) ∧ Scores G e p L b := by
  classical
  obtain ⟨d,C,B,hc,hB,u⟩ := (h.matching (accepts _ b)).mpr ((accepts_iff ..).mpr hb)
  refine ⟨d+1,C,B,hc,hB,fun N hN => ?_⟩
  obtain ⟨V,i,G,a,hV,ha⟩ := u N hN
  refine ⟨V,i,inferInstance,G,keys a,hV,ha.base.connected,ha.optional,?_,
    fun A => ⟨(ha.geometry A).degree,(ha.geometry A).girth⟩,scores h ha.report⟩
  have he : endpoint (keys a) = a ∘ Sum.inr := by
    funext z
    rcases z with ⟨j,_|_⟩ <;> rfl
  rw [he]
  exact (ha.base.thin Sum.inr_injective).far

theorem readout [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {e : Option (Slot L) → V × V} (h : Scores G e p L (chosen L)) (E : Finset ℕ)
    (he : E ⊆ Icc 1 L) (s : ℕ) :
    let H := Diagram.select G e (program L E)
    foldPrice H s = base p s ∧
      foldPrice (H ⊔ edge (e none).1 (e none).2) s = base p s + if s ∈ E then 1 else 0 := by
  dsimp only
  rw [← select_insert,(h _).2.2,(h _).2.2,selected_bit E he,bit_of (s ∈ E)]
  simp [bit,chosen,program]

end FracDenom.Eleven
