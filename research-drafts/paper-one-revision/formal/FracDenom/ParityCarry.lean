/-
Keep prescribed lists simultaneously at every port. At equality
the converse follows from synchronization. This transports the
entire vector of counts, including all the missing corners.
-/
import FracDenom.ParityRank

open Finset SimpleGraph
namespace FracDenom.Canopy

variable {V Ω : Type} [Fintype V] {R : SimpleGraph V} {S : Finset V}
    {p k b g s : ℕ} {B : V → Slot V} {J : Blocks B}

theorem Machine.all_ports [Fintype Ω] [DecidableEq Ω] (h : Machine R S p k b g B J)
    {G : SimpleGraph V} (he : p*s ≤ k*Fintype.card Ω) (f : Fold G Ω s) :
    ∃ u : Fold (net B J G) Ω s, ∀ v w, u.colors (pin B v w) = f.colors v := by
  choose u hu using fun i => (h.good i).fill he (f.colors i) (f.size i)
  refine ⟨⟨fun x => (u x.1).colors x.2,fun x => (u x.1).size x.2,?_⟩,
    fun i w => hu i (some w)⟩
  rintro x y (a|⟨v,e⟩)
  · rw [a.2.1,a.2.2,hu,hu]
    exact f.separate a.1
  · obtain ⟨i,j,hij,rfl,rfl⟩ := (map_adj ..).mp e
    exact (u v).separate hij

end FracDenom.Canopy
namespace FracDenom.Parity
open Diagram Canopy

variable {V : Type} {j D g s n : ℕ} {G R : SimpleGraph V} {e : Fin j → V × V}
    {S T : AddSubmonoid ℕ} {U : Finset V} {B : V → Slot V} {J : Blocks B} {z : Fin j → ℕ}

def keys (B : V → Slot V) (e : Fin j → V × V) (i : Fin j) :=
  (pin B (e i).1 (e i).2,pin B (e i).2 (e i).1)

theorem embed (J : Blocks B) (G : SimpleGraph V) (e : Fin j → V × V) (A : Finset (Fin j)) :
    Diagram.select (net B J G) (keys B e) A = net B J (Diagram.select G e A) := by
  induction A using Finset.induction_on with
  | empty => rw [select_empty,select_empty]
  | insert i A _ ih =>
    rw [select_insert,select_insert,ih,net_edge]; rfl

theorem matching_keys (h : Optional G e) (J : Blocks B) :
    Optional (net B J G) (keys B e) := by
  have he (p : Fin j × Bool) : (endpoint (keys B e) p).1 = endpoint e p := by
    rcases p with ⟨_,_|_⟩ <;> rfl
  exact ⟨fun a b hb => h.independent (by rw [← he,← he,hb]),
    fun i h₁ => h.absent i ((read_edge ..).mp h₁)⟩

variable [Fintype V]

theorem Shows.move (h : Machine R U 3 1 D g B J) (hn : 3*s ≤ n)
    (he : Shows G e s n z) : Shows (net B J G) (keys B e) s n z := by
  obtain ⟨Ω,i,k,f,hc,hf⟩ := he
  obtain ⟨u,hu⟩ := h.all_ports (by rw [hc,one_mul]; exact hn) f
  refine ⟨Ω,i,k,u,hc,fun a => ?_⟩
  rw [← hf,Fold.joint,Fold.joint,keys,hu,hu]

theorem Shows.read (h : Machine R U 3 1 D g B J)
    (he : Shows (net B J G) (keys B e) s (3*s) z) : Shows G e s (3*s) z := by
  obtain ⟨Ω,i,k,f,hc,hf⟩ := he
  have ht : 3*s = 1*Fintype.card Ω := by omega
  obtain ⟨u,hu⟩ := h.back G ht f
  refine ⟨Ω,i,k,u,hc,fun a => ?_⟩
  simp only [id_eq] at hu
  rw [← hf,Fold.joint,Fold.joint,keys,h.port ht,h.port ht,hu,hu]

variable [DecidableEq V]

structure Installed (S T : AddSubmonoid ℕ) (D g : ℕ) (G : SimpleGraph V) (e : Fin j → V × V) :
    Prop extends Display S T G e where
  switches : Optional G e
  linked : G.Connected
  degree : DegLE (Diagram.select G e univ) D
  wide : g ≤ (Diagram.select G e univ).egirth

theorem install (h : Machine (Diagram.select G e univ) U 3 1 D g B J)
    (hu : U.Nonempty) (he : Optional G e) (hc : G.Connected) (hf : Display S T G e) :
    Installed S T (degree 3 D) g (net B J G) (keys B e) := by
  refine ⟨⟨?_,fun s z => ?_,fun s z hz => Shows.move h (by omega) (hf.spare _ _ hz)⟩,
    matching_keys he J,h.connected hc,?_,?_⟩
  · simpa using h.lower G hu
  · rw [← hf.exact]
    exact ⟨Shows.read h,Shows.move h le_rfl⟩
  · rw [embed]; exact h.deg
  · rw [embed]; exact h.wide

end FracDenom.Parity
