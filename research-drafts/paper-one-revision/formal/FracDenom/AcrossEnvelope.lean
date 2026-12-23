/-
A least extension spectrum subject to requirements at possibly
different prices. It also has exactly the prescribed tight slice.
-/
import FracDenom.AcrossLift

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Palettes Rings

variable {M I V : Type} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] {p k : ℕ} {E : AddSubmonoid (Record M)}
    {P : I → Layer p k} {a : M → Point P} {G : SimpleGraph V} {b : M → V}

def Compatible (E : AddSubmonoid (Record M)) (i j : M) :=
  ∀ z ∈ E, ∀ w, z.2 w ≠ 0 → w i → ¬w j

theorem compatible (he : E ≤ laws G b) {i j} (hj : G.Adj (b i) (b j)) : Compatible E i j := by
  intro z hz w hw hi hd
  obtain ⟨Ω,r,u,f,_,hf⟩ := mem.mp (he hz)
  rw [data_of_fold] at hf
  rw [← hf] at hw
  obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  rw [← (mem_filter.mp ho).2] at hi hd
  simp only [membership,decide_eq_true_eq,Function.comp_apply] at hi hd
  exact Finset.disjoint_left.mp (f.separate hj) hi hd

theorem ListOf.edge (l : ListOf E a) (h : Input p k E) (i j : M) :
    (Palettes.graph P).Adj (a i) (a j) ↔ Compatible E i j := by
  refine ⟨compatible ((l.test h).mpr (projection a)),fun he r => ?_⟩
  apply Finset.disjoint_left.mpr
  intro o ho ho'
  exact he _ (l.each r) _ (present (rowsAt a r) o)
    (decide_eq_true ho) (decide_eq_true ho')

structure ExactBase (p k : ℕ) (E : AddSubmonoid (Record M)) (G : SimpleGraph V)
    (b : M → V) : Prop where
  connected : G.Connected
  marks : Function.Injective b
  lower : (p:ℝ)/k ≤ fracChromaticNumber G
  accepts : E ≤ laws G b
  exact : ∀ z ∈ laws G b, p*z.1 = k*size z → z ∈ E

structure Envelope (p k : ℕ) (E : AddSubmonoid (Record M)) (R : SimpleGraph M)
    (G : SimpleGraph V) (b : M → V) : Prop extends ExactBase p k E G b where
  induced : ∀ i j, G.Adj (b i) (b j) ↔ R.Adj i j ∧ Compatible E i j
  least : ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {c : M → W},
    Function.Injective c → Bounded H c R → E ≤ laws H c → laws G b ≤ laws H c

theorem ListOf.envelope (l : ListOf E a) (h : Ratio p k) (e : Input p k E) (R : SimpleGraph M) :
    Envelope p k E R (copy R (Palettes.graph P) a) Sum.inl := by
  have hc := connected R _ a (Palettes.connected h P) (neighbor h)
  have hl := respects R _ a (lower h P)
  have hp := (l.test (G := Palettes.graph P) (b := a) e).mpr (projection a)
  refine ⟨⟨hc,Sum.inl_injective,hl,hp.trans (reverse (collapse R _ a) (fun _ => rfl)),
    fun _ hz ht => copy_rigid h (fun i _ => l.each i) hz ht⟩,?_,?_⟩
  · intro i j
    rw [induced,l.edge e,and_comm]
  · intro W r t H c hi hd hu
    exact copy_min hi hd ((l.test e).mp hu)

theorem Input.envelope (e : Input p k E) (h : Ratio p k) (hp : ∃ z ∈ E, 0 < z.1)
    (R : SimpleGraph M) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (b : M → V), Envelope p k E R G b := by
  classical
  obtain ⟨I,i,P,a,l⟩ := e.list
  have := l.nonempty hp
  exact ⟨_,inferInstance,inferInstance,_,_,l.envelope h e R⟩

theorem Input.exact (e : Input p k E) (h : Ratio p k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (b : M → V),
      ExactBase p k E G b ∧ ∀ i j, ¬G.Adj (b i) (b j) := by
  classical
  obtain ⟨I,i,P,a,l⟩ := e.list
  obtain ⟨D,d,hd,hi,ha⟩ := dummy h M
  let Q (j : Option I) := j.elim D P
  let b (r : M) : Point Q
    | none => d r
    | some j => a r j
  refine ⟨_,inferInstance,inferInstance,Palettes.graph Q,b,
    ⟨Palettes.connected h Q,fun _ _ he => hi (congrFun he none),lower h Q,
    (l.test e).mpr (fun j => projection b (some j)),fun z hz ht => rigid b h ?_ hz ht⟩,
    fun x y he => ha x y (he none)⟩
  rintro (_|j) hj
  · exact (hd hj).elim
  · exact l.each j

end FracDenom.Tables.Across
