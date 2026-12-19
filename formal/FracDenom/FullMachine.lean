/-
One connected bounded-degree graph of prescribed girth realizes an
arbitrary finite antitone diagram of complete joint laws. Its marks
are distinct and available for further single-edge tests. At every
strictly higher price through the horizon they are completely free.
-/
import FracDenom.FullCore
import FracDenom.FullTransport
import FracDenom.FullFinite
import FracDenom.ProductConnect

open Finset SimpleGraph
namespace FracDenom.Tables
open Distant Diagram Rings

variable {J M V I : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
    [Fintype I] {p k g L : ℕ} {D : Family J M} {A : ListOf p k D I}
    [Fintype V] [DecidableEq V]

structure Setting (A : ListOf p k D I) (T : Finset J) (L : ℕ)
    (G : SimpleGraph V) (a : M → V) : Prop where
  connected : G.Connected
  lower : (p:ℝ)/k ≤ fracChromaticNumber G
  tight : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → ∀ v, f.TightAt v
  exact : ∀ t z, Seen G a (k*t) (p*t) z ↔ (t,z) ∈ D T
  real : ∀ z, AtWeight G a ((p:ℝ)/k) z ↔ A.hull T z
  spare : Free G a p k L

structure Machine (A : ListOf p k D I) (g L : ℕ) (G : SimpleGraph V) (e : J → V × V)
    (a : M → V) : Prop where
  switches : Optional G e
  marks : Function.Injective a
  free : ∀ i j, a i ≠ endpoint e j
  degree : DegLE (select G e univ) (quota p+1)
  wide : g ≤ (select G e univ).egirth
  extra : ∀ i j, ¬(select G e univ).Adj (a i) (a j) ∧
    DegLE (select G e univ ⊔ edge (a i) (a j)) (quota p+1) ∧
    g ≤ (select G e univ ⊔ edge (a i) (a j)).egirth
  run : ∀ T, Setting A T L (select G e T) a

def Attains (p k g L : ℕ) (D : Family J M) :=
  ∃ (I : Type) (_ : Fintype I) (A : ListOf p k D I)
    (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (e : J → V × V) (a : M → V), Machine A g L G e a

theorem synthesize_bound (h : Ratio p k) (A : ListOf p k D I) :
    ∃ m : ℕ, ∀ g L : ℕ, 0 < L →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (e : J → V × V) (a : M → V), Machine A g L G e a ∧
    (Fintype.card V:ℝ) ≤ (m:ℝ)*2*(Distant.order p g m+budget p k 1 L*Girth.layers p g) := by
  classical
  obtain ⟨B⟩ := layout A h
  let V := Palettes.Point B.P
  let G := Palettes.graph B.P
  refine ⟨Fintype.card V,?_⟩
  intro g L hl
  obtain ⟨U,j,l,E,hv,he⟩ := Distant.host h V g hl
  have hm (T) : E.net (B.net T) = select (E.net G) (E.keys B.e) T :=
    E.selected G B.e T
  refine ⟨_,inferInstance,inferInstance,E.net G,E.keys B.e,E.tip ∘ B.a,
    ⟨E.optional B.switches,E.tip_injective.comp B.marks,fun _ _ => E.clear_tip _ _,
    ?_,?_,?_,?_⟩,hv⟩
  · rw [← hm]; exact E.degree_net _
  · rw [← hm]; exact E.wide_net _
  · intro i j
    rw [← hm]
    exact ⟨E.no_tip _ _ _,E.degree_edge _ _ _,E.wide_edge _ _ _⟩
  intro T
  rw [← hm]
  have hc := Palettes.connected h B.P
  have hd : (B.net T).Connected := by
    let u : G →g B.net T := ⟨id,fun e => B.sub T e⟩
    exact @Connected.mk _ _ (fun x y => (hc x y).map u) hc.nonempty
  obtain ⟨x⟩ := hd.nonempty
  exact ⟨E.connected_net _ hd,E.lower_net _ x,E.tight_net _,
    fun t z => (read_seen E z).trans (B.counts h T t z),
    fun z => (read_weight E h.den (Palettes.filter_tight h (B.sub T)) z).trans (B.laws h T z),
    free E h he B.marks⟩

theorem synthesize (h : Ratio p k) (A : ListOf p k D I) (g L : ℕ) (hl : 0 < L) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (e : J → V × V) (a : M → V), Machine A g L G e a := by
  obtain ⟨_,he⟩ := synthesize_bound h A
  obtain ⟨V,i,j,G,e,a,hg,_⟩ := he g L hl
  exact ⟨V,i,j,G,e,a,hg⟩

theorem Regular.realize (h : Ratio p k) (e : Regular p k D) (g L : ℕ) (hl : 0 < L) :
    Attains p k g L D := by
  obtain ⟨I,i,_,⟨A⟩⟩ := e.list
  exact ⟨I,i,A,synthesize h A g L hl⟩

theorem characterization (h : Ratio p k) (g L : ℕ) (hl : 0 < L) :
    Attains p k g L D ↔ Regular p k D := by
  refine ⟨?_,fun e => e.realize h g L hl⟩
  rintro ⟨I,i,A,V,n,l,G,e,a,q⟩
  have he : D = fun T => spectrum p k (select G e T) a := by
    funext T
    ext z
    rw [spectrum_iff,(q.run T).exact]
  rw [he]
  exact necessary _ (select_mono G e) a p k

end FracDenom.Tables
