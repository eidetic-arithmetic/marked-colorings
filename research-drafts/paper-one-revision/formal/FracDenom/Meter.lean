/-
A regular count program for a rational meter. Two binary registers
are read in parallel. Two further chains amplify the discrepancies
at the far end. The number of wires and additions per step is fixed.
-/
import FracDenom.SoftPins

namespace FracDenom.Meter

inductive Reg
  | O | T | X | Y | XX | YY | D | E | M | Z
  deriving DecidableEq

open Reg
instance : Fintype Reg := ⟨{O,T,X,Y,XX,YY,D,E,M,Z},by intro x; cases x <;> simp⟩

abbrev Var (h : ℕ) := Fin (h+1) × Reg
abbrev Triple (h : ℕ) := Var h × Var h × Var h
abbrev Slot (h : ℕ) := Fin (h+1) × Fin 10

variable {h u v : ℕ}

def pos (h i : ℕ) : Fin (h+1) := ⟨min i h,by omega⟩

lemma at_level (i : ℕ) (e : i ≤ h) : (pos h i).val = i := min_eq_left e

lemma as_pos (i : Fin (h+1)) : pos h i.val = i := Fin.ext (at_level _ (by omega))

def digit (a i : ℕ) := a / 2^i % 2

def term (a : ℕ) (i : Fin (h+1)) : Var h := (i,if digit a i.val = 0 then O else T)

def block (u v : ℕ) (i : Fin (h+1)) : Fin 10 → Triple h :=
  let j := pos h (i.val+1)
  let pad := ((i,O),(i,O),(i,O))
  let step (a : Triple h) := if i.val < h then a else pad
  let head (a : Triple h) := if i.val = 0 then a else pad
  ![pad,step ((i,T),(i,O),(j,T)),
    step ((j,X),(j,X),(i,XX)),step ((i,XX),term u i,(i,X)),
    step ((j,Y),(j,Y),(i,YY)),step ((i,YY),term v i,(i,Y)),
    step ((j,D),(j,D),(i,D)),step ((j,E),(j,E),(i,E)),
    head ((i,Z),(i,D),(i,M)),head ((i,X),(i,E),(i,M))]

def instructions (h u v : ℕ) (k : Fin ((h+1)*10)) : Triple h :=
  block u v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def prog (h u v : ℕ) : Count.Prog (Var h) where
  eqs := []
  adds := List.ofFn (instructions h u v)
  fulls := [(0,Y)]
  zeros := [(Fin.last h,X),(Fin.last h,Y),(Fin.last h,D),(Fin.last h,E)]

def slot (k : Fin (prog h u v).adds.length) : Slot h :=
  finProdFinEquiv.symm (k.cast List.length_ofFn)

lemma slot_inj : Function.Injective (slot (h := h) (u := u) (v := v)) := by
  intro a b he
  exact Fin.ext (congrArg (Fin.val (n := (h+1)*10)) (finProdFinEquiv.symm.injective he))

lemma get (k : Fin (prog h u v).adds.length) :
    (prog h u v).adds.get k = block u v (slot k).1 (slot k).2 := by
  rw [List.get_eq_getElem]
  simp only [prog,List.getElem_ofFn]
  rfl

lemma mem (i : Fin (h+1)) (j : Fin 10) : block u v i j ∈ (prog h u v).adds := by
  refine List.mem_ofFn.mpr ⟨finProdFinEquiv (i,j),?_⟩
  simp [instructions]

variable {R : Type} [Add R]

def Eqn (f : Var h → R) (a : Triple h) := f a.1 + f a.2.1 = f a.2.2

def Adds (h u v : ℕ) (f : Var h → R) := ∀ i j, Eqn f (block u v i j)

theorem adds_iff {f : Var h → R} :
    Adds h u v f ↔ ∀ a ∈ (prog h u v).adds, Eqn f a :=
  ⟨fun e a ha => by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
    rw [get]
    exact e _ _,fun e i j => e _ (mem _ _)⟩

theorem adds_of_sol [LE R] [Zero R] {s : R} {f : Var h → R}
    (e : (prog h u v).Sol s f) : Adds h u v f := adds_iff.mpr e.1.2.1

end FracDenom.Meter
