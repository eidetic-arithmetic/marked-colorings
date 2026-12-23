/-
A lifted list system on a connected graph of two-step moves.
-/
import FracDenom.MedianRoot

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}
variable {I J : Type} [Fintype J] {P : I → List Ω} {B : J → I} {s t : ℕ}
variable {A C R : Finset Ω}
variable {D : I → I → Prop} {U V : I → Finset Ω} {Q : I → List Ω}
    {i j k l : I} {g : I → I → Ω}

structure Link (D : I → I → Prop) : Prop where
  symm : ∀ {i j}, D i j → D j i
  next : ∀ i, ∃ j, D i j
  law : ∀ {α : Type} (f : I → α), (∀ i j k, D i k → D j k → f i = f j) → ∀ i j, f i = f j

theorem Link.edges (h : Link D) {α : Type} (F : I → I → α)
    (a : ∀ i j k, D i k → D j k → F i k = F j k)
    (b : ∀ i j k, D i j → D i k → F i j = F i k)
    (hi : D i j) (hk : D k l) : F i j = F k l := by
  choose z hz using h.next
  have hc : ∀ i j, F i (z i) = F j (z j) := by
    apply h.law (fun i => F i (z i))
    intro u v w hu hv
    exact (b u _ _ (hz u) hu).trans ((a u v w hu hv).trans (b v _ _ hv (hz v)))
  exact (b i _ _ hi (hz i)).trans ((hc i k).trans (b k _ _ (hz k) hk))

structure Track (D : I → I → Prop) (U : I → Finset Ω) (P : I → List Ω) : Prop where
  clean : ∀ i, Clean (P i)
  turn : ∀ {i j k}, D i k → D j k → ∀ {x y}, x ∉ U i → y ∉ U j →
    insert x (U i) = insert y (U j) → move x (P i) = move y (P j)

theorem Track.shifted (h : Track D U P) (a : Ω) :
    Track D U (fun i => shift a (P i)) := by
  refine ⟨fun i => clean_shift ..,?_⟩
  intro i j k hi hj x y hx hy hu
  rw [← shift_move,← shift_move,h.turn hi hj hx hy hu]

theorem best (B : J → I) (h : ∃ P, Track D U P) :
    ∃ P, Track D U P ∧ Balanced B P := minimize B h fun _ hp => hp.shifted

structure Pairing (D : I → I → Prop) (U V : I → Finset Ω) (R : Finset Ω)
    (g : I → I → Ω) : Prop where
  fresh : ∀ {i j}, D i j → g i j ∉ U i
  extend : ∀ {i j}, D i j → insert (g i j) (U i) = R \ V j
  apart : ∀ {i j}, D i j → g i j ∉ V j
  extend' : ∀ {i j}, D i j → insert (g i j) (V j) = R \ U i

theorem Pairing.rev (w : Pairing D U V R g) (h : Link D) :
    Pairing D V U R (fun i j => g j i) :=
  ⟨fun e => w.apart (h.symm e),fun e => w.extend' (h.symm e),
    fun e => w.fresh (h.symm e),fun e => w.extend (h.symm e)⟩

theorem Track.next (h : Track D U P) (w : Pairing D U V R g) (a : D i k) (b : D j k) :
    move (g i k) (P i) = move (g j k) (P j) :=
  h.turn a b (w.fresh a) (w.fresh b) ((w.extend a).trans (w.extend b).symm)

theorem Track.constant (h : Track D U P) (w : Pairing D U V R g) (u : Link D) :
    ∀ i j, root (P i) (U i) = root (P j) (U j) := by
  apply u.law (fun i => root (P i) (U i))
  intro i j k a b
  exact root_step (w.fresh a) (w.fresh b) ((w.extend a).trans (w.extend b).symm)
    (h.next w a b)

end FracDenom.Median
