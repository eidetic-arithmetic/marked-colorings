/-
An occurrence wire occupies the level of the variable it reads.
The representatives used by the middle sector therefore preserve
level, even though they are chosen from a quotient.
-/
import FracDenom.MeterCore

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 800000
namespace FracDenom.Meter
open Reg SectorProg

variable {h u v : ℕ}
abbrev Floor (h : ℕ) := Fin (h+2)
abbrev Gate (h u v : ℕ) := Fin (prog h u v).adds.length

def arg (k : Gate h u v) (j : Fin 3) : Var h :=
  let a := (prog h u v).adds.get k
  ![a.1,a.2.1,a.2.2] j

def site (k : Gate h u v) : Floor h := (slot k).1.castSucc

def wire : Wire h u v → Floor h
  | .inl a => a.1.castSucc
  | .inr (.inl _) => Fin.last _
  | .inr (.inr (k,i)) => (arg k i).1.castSucc

def check : Test h u v → Floor h
  | .inl k => site k
  | .inr _ => Fin.last _

def table : Direct.T (Wire h u v) (Test h u v) → Floor h
  | .inl _ => Fin.last _
  | .inr (.inl (.inl w,_)) => wire w
  | .inr (.inl (.inr e,_)) => e.elim
  | .inr (.inr t) => check t

def stage (x : Node h u v) := table x.1

lemma rep (w : Wire h u v) : wire (Direct.rep (sys (prog h u v)) w) = wire w := by
  apply Direct.rep_value
  rintro (i|⟨k,j⟩)
  · exact Fin.elim0 i
  · rfl

def Within (p q : Floor h) := p.val ≤ q.val ∧ q.val ≤ p.val+1

theorem between (k : Gate h u v) (i : Fin 3) :
    Within (site k) (arg k i).1.castSucc := by
  let a := (slot k).1
  let b := pos h (a.val+1)
  have h1 : Within a.castSucc a.castSucc := ⟨le_rfl,Nat.le_succ _⟩
  have h2 : Within a.castSucc b.castSucc := by
    simp only [Within,b,pos,Fin.val_castSucc]
    omega
  unfold arg
  rw [get]
  change Within a.castSucc (![ (block u v a (slot k).2).1, (block u v a (slot k).2).2.1,
    (block u v a (slot k).2).2.2] i).1.castSucc
  generalize (slot k).2 = j
  unfold block
  split_ifs <;> fin_cases j <;> fin_cases i <;> first | exact h1 | exact h2

def Close (p q : Floor h) :=
  p.val = h+1 ∨ q.val = h+1 ∨ (p.val ≤ q.val+1 ∧ q.val ≤ p.val+1)

theorem Close.symm {p q : Floor h} (e : Close p q) : Close q p := by
  unfold Close at *
  tauto

lemma same (p : Floor h) : Close p p := Or.inr (Or.inr ⟨Nat.le_succ _,Nat.le_succ _⟩)

lemma nearby {p a b : Floor h} (e : Within p a) (f : Within p b) : Close a b := by
  unfold Within at *
  exact Or.inr (Or.inr (by omega))

def read (t : Test h u v) (j : Fin 3) := wire ((sys (prog h u v)).lit t j).1

theorem read_add (k : Gate h u v) (j : Fin 3) :
    Within (site k) (read (.inl k) j) := by
  fin_cases j
  · exact between k 0
  · exact between k 1
  · exact between k 2

theorem together (t : Test h u v) (i j : Fin 3) :
    Close (read t i) (read t j) := by
  rcases t with k|t
  · exact nearby (read_add k i) (read_add k j)
  have aux (r : Fin 3) (hr : r ≠ 0) :
      (read (h := h) (u := u) (v := v) (.inr t) r).val = h+1 := by
    rcases t with _|_|_ <;> fin_cases r <;> first | exact (hr rfl).elim | rfl
  by_cases ei : i = 0
  · by_cases ej : j = 0
    · rw [ei,ej]; exact same _
    · exact Or.inr (Or.inl (aux j ej))
  · exact Or.inl (aux i ei)

theorem selector (t : Test h u v) (i : Fin 3) : Close (check t) (read t i) := by
  rcases t with k|t
  · exact nearby ⟨le_rfl,Nat.le_succ _⟩ (read_add k i)
  · exact Or.inl rfl

end FracDenom.Meter
