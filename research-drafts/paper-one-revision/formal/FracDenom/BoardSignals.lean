/-
Signal propagation through the 19 splitters and the 25-vertex crossing.
The sets themselves, with no permutation of the palette, agree at the pins.
-/
import FracDenom.BoardPorts
import FracDenom.PlanarCrossover

open Finset

namespace FracDenom.Board.Tile
open PlanarCrossover

section Counting
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}

lemma covers (n : Fintype.card Ω = 3 * s) {a b c : Finset Ω}
    (ha : a.card = s) (hb : b.card = s) (hc : c.card = s)
    (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) (w : Ω) :
    w ∈ a ∨ w ∈ b ∨ w ∈ c := by
  have h : a ∪ (b ∪ c) = univ := by
    refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_univ, n, card_union_of_disjoint (disjoint_union_right.mpr ⟨ab,ac⟩),
      card_union_of_disjoint bc, ha, hb, hc]
    omega
  simpa only [mem_union] using (h.symm ▸ mem_univ w : w ∈ a ∪ (b ∪ c))

lemma third (n : Fintype.card Ω = 3 * s) {a b c d : Finset Ω}
    (ha : a.card = s) (hb : b.card = s) (hc : c.card = s) (hd : d.card = s)
    (ac : Disjoint a c) (ad : Disjoint a d) (bc : Disjoint b c)
    (bd : Disjoint b d) (cd : Disjoint c d) : a = b := by
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro w hw
  rcases covers n hb hc hd bc bd cd w with h | h | h
  · exact h
  · exact absurd h (Finset.disjoint_left.mp ac hw)
  · exact absurd h (Finset.disjoint_left.mp ad hw)

end Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def splitter : Fin 19 → Fin 8 → Pin :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![8, 9, 10, 11, 12, 7, 13, 14],
   ![15, 16, 17, 18, 19, 14, 20, 21], ![22, 23, 24, 25, 26, 27, 28, 29],
   ![30, 31, 32, 33, 34, 29, 35, 36], ![37, 38, 39, 40, 41, 36, 42, 43],
   ![44, 45, 46, 47, 48, 49, 50, 51], ![52, 53, 54, 55, 56, 51, 57, 58],
   ![59, 60, 61, 62, 63, 64, 65, 66], ![67, 68, 69, 70, 71, 66, 72, 73],
   ![74, 75, 76, 77, 78, 79, 80, 81], ![82, 83, 84, 85, 86, 81, 87, 88],
   ![89, 90, 91, 92, 93, 94, 95, 96], ![97, 98, 99, 100, 101, 102, 103, 104],
   ![105, 106, 107, 108, 109, 110, 111, 112], ![113, 114, 115, 116, 117, 118, 119, 120],
   ![121, 122, 123, 124, 125, 126, 127, 128], ![129, 130, 131, 132, 133, 128, 134, 135],
   ![136, 137, 138, 139, 140, 141, 142, 143]]

private abbrev Wired (z : Fin 8 → Pin) :=
  (graph .free).Adj (z 0) (z 1) ∧
  (graph .free).Adj (z 0) (z 2) ∧
  (graph .free).Adj (z 1) (z 2) ∧
  (graph .free).Adj (z 0) (z 3) ∧
  (graph .free).Adj (z 0) (z 4) ∧
  (graph .free).Adj (z 3) (z 4) ∧
  (graph .free).Adj (z 3) (z 5) ∧
  (graph .free).Adj (z 4) (z 5) ∧
  (graph .free).Adj (z 1) (z 3) ∧
  (graph .free).Adj (z 4) (z 6) ∧
  (graph .free).Adj (z 2) (z 6) ∧
  (graph .free).Adj (z 1) (z 7) ∧
  (graph .free).Adj (z 2) (z 7)

private lemma wires : ∀ i, Wired (splitter i) := by decide +kernel

private def parent : Pin → Pin :=
  ![0, 1, 2, 3, 4, 5, 5, 5, 8, 9, 10, 11, 12, 7,
   7, 15, 16, 17, 18, 19, 14, 14, 22, 23, 24, 25, 26, 27,
   27, 27, 30, 31, 32, 33, 34, 29, 29, 37, 38, 39, 40, 41,
   36, 36, 44, 45, 46, 47, 48, 49, 49, 49, 52, 53, 54, 55,
   56, 51, 51, 59, 60, 61, 62, 63, 64, 64, 64, 67, 68, 69,
   70, 71, 66, 66, 74, 75, 76, 77, 78, 79, 79, 79, 82, 83,
   84, 85, 86, 81, 81, 89, 90, 91, 92, 93, 94, 94, 94, 97,
   98, 99, 100, 101, 102, 102, 102, 105, 106, 107, 108, 109, 110, 110,
   110, 113, 114, 115, 116, 117, 118, 118, 118, 121, 122, 123, 124, 125,
   126, 126, 126, 129, 130, 131, 132, 133, 128, 128, 136, 137, 138, 139,
   140, 141, 141, 141, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 157, 158, 159, 160, 161, 162, 163]

private def which : Pin → Fin 19 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
   0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0,
   0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0,
   0, 0, 6, 6, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0,
   0, 8, 8, 0, 0, 0, 0, 0, 9, 9, 0, 0, 0, 0, 0, 0,
   10, 10, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 12,
   12, 0, 0, 0, 0, 0, 0, 13, 13, 0, 0, 0, 0, 0, 0, 14,
   14, 0, 0, 0, 0, 0, 0, 15, 15, 0, 0, 0, 0, 0, 0, 16,
   16, 0, 0, 0, 0, 0, 17, 17, 0, 0, 0, 0, 0, 0, 18, 18,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0]

private def root (x : Pin) := parent (parent (parent x))

private lemma step : ∀ v : Pin, v = parent v ∨
    ((v = splitter (which v) 6 ∨ v = splitter (which v) 7) ∧
      parent v = splitter (which v) 5) := by decide +kernel

private def rep : Fin 25 → Pin :=
  ![5, 27, 49, 64, 79, 94, 102, 110, 118, 126,
   141, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 157]

private def contact (u v : Fin 25) : Pin :=
  if u = 0 then
        if v = 4 then 20 else
        if v = 5 then 21 else
        if v = 11 then 21 else
        if v = 13 then 20 else rep u else
  if u = 1 then
        if v = 6 then 28 else
        if v = 9 then 35 else
        if v = 11 then 28 else
        if v = 15 then 35 else rep u else
  if u = 2 then
        if v = 8 then 50 else
        if v = 9 then 50 else
        if v = 12 then 57 else rep u else
  if u = 3 then
        if v = 4 then 65 else
        if v = 14 then 72 else
        if v = 17 then 65 else rep u else
  if u = 4 then
        if v = 0 then 80 else
        if v = 3 then 88 else
        if v = 5 then 80 else
        if v = 13 then 87 else
        if v = 17 then 87 else rep u else
  if u = 5 then
        if v = 0 then 95 else
        if v = 4 then 95 else
        if v = 20 then 96 else rep u else
  if u = 6 then
        if v = 5 then 103 else
        if v = 10 then 104 else
        if v = 11 then 103 else
        if v = 21 then 104 else rep u else
  if u = 7 then
        if v = 3 then 112 else
        if v = 4 then 111 else
        if v = 12 then 112 else
        if v = 19 then 111 else rep u else
  if u = 8 then
        if v = 2 then 120 else
        if v = 7 then 119 else
        if v = 10 then 119 else rep u else
  if u = 9 then
        if v = 2 then 134 else
        if v = 6 then 127 else
        if v = 8 then 134 else
        if v = 22 then 127 else
        if v = 23 then 135 else rep u else
  if u = 10 then
        if v = 5 then 142 else
        if v = 6 then 142 else
        if v = 7 then 143 else
        if v = 20 then 143 else rep u else
  rep u

private lemma routes : ∀ u v : Fin 25, x25Adj u v = true →
    root (contact u v) = rep u ∧
    (graph .free).Adj (contact u v) (contact v u) := by decide +kernel

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ} {o : Op}
    (f : Fold (graph o) Ω s) (n : Fintype.card Ω = 3 * s)
include n

private lemma splitter_sound (i : Fin 19) :
    f.colors (splitter i 6) = f.colors (splitter i 5) ∧
    f.colors (splitter i 7) = f.colors (splitter i 5) := by
  have hh {u v : Pin} (h : (graph .free).Adj u v) := f.separate (base_sub o h)
  obtain ⟨a,b,c,d,e,g,h,j,k,l,m,p,q⟩ := wires i
  have h23 := third n (f.size _) (f.size _) (f.size _) (f.size _)
    (hh b).symm (hh c).symm (hh d).symm (hh k).symm (hh a)
  have h14 := third n (f.size _) (f.size _) (f.size _) (f.size _)
    (hh a).symm (hh k) (hh e).symm (hh g).symm (hh d)
  have h36 := hh m
  have h37 := hh q
  have h47 := hh p
  rw [h23] at h36 h37
  rw [h14] at h47
  exact ⟨third n (f.size _) (f.size _) (f.size _) (f.size _)
      h36.symm (hh l).symm (hh h).symm (hh j).symm (hh g),
    third n (f.size _) (f.size _) (f.size _) (f.size _)
      h37.symm h47.symm (hh h).symm (hh j).symm (hh g)⟩

private lemma to_root (v : Pin) : f.colors v = f.colors (root v) := by
  have aux (x : Pin) : f.colors x = f.colors (parent x) := by
    rcases step x with h | ⟨h, hp⟩
    · exact congrArg f.colors h
    rw [hp]
    rcases h with h | h
    · exact (congrArg f.colors h).trans (splitter_sound f n (which x)).1
    · exact (congrArg f.colors h).trans (splitter_sound f n (which x)).2
  exact (aux v).trans ((aux _).trans (aux _))

private lemma through :
    f.colors (rep 0) = f.colors (rep 2) ∧ f.colors (rep 1) = f.colors (rep 3) := by
  have disj (u v : Fin 25) (h : x25Adj u v = true) :
      Disjoint (f.colors (rep u)) (f.colors (rep v)) := by
    have h' : x25Adj v u = true := (show x25Graph.Adj u v from h).symm
    have a := to_root f n (contact u v)
    have b := to_root f n (contact v u)
    rw [(routes u v h).1] at a
    rw [(routes v u h').1] at b
    rw [← a, ← b]
    exact f.separate (base_sub o (routes u v h).2)
  have aux (w : Ω) : (w ∈ f.colors (rep 0) ↔ w ∈ f.colors (rep 2)) ∧
      (w ∈ f.colors (rep 1) ↔ w ∈ f.colors (rep 3)) := by
    have h := x25_triangle_hitting_sync (fun v => decide (w ∈ f.colors (rep v)))
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide] at h
    apply h
    · intro u v he hw
      exact Finset.disjoint_left.mp (disj u v he) hw
    · intro t ht
      obtain ⟨a,b,c⟩ := x25Tris_valid t ht
      exact covers n (f.size _) (f.size _) (f.size _)
        (disj _ _ a) (disj _ _ c).symm (disj _ _ b) w
  exact ⟨Finset.ext fun w => (aux w).1, Finset.ext fun w => (aux w).2⟩

theorem outgoing (d : Bool) (i : Fin 2) :
    f.colors (pin d true i) = f.colors (send d) := by
  have h : root (pin d true i) = send d := by revert d i; decide +kernel
  exact (to_root f n _).trans (congrArg f.colors h)

theorem cross (d : Bool) : f.colors (send d) = f.colors (receive d) := by
  rw [to_root f n (receive d)]
  cases d
  · exact (through f n).2
  · exact (through f n).1

omit n [Fintype Ω] [DecidableEq Ω] in
lemma incoming (d : Bool) :
    Disjoint (f.colors (receive d)) (f.colors (pin d false 0)) ∧
    Disjoint (f.colors (receive d)) (f.colors (pin d false 1)) ∧
    Disjoint (f.colors (pin d false 0)) (f.colors (pin d false 1)) := by
  have e : (graph .free).Adj (receive d) (pin d false 0) ∧
      (graph .free).Adj (receive d) (pin d false 1) ∧
      (graph .free).Adj (pin d false 0) (pin d false 1) := by revert d; decide +kernel
  exact ⟨f.separate (base_sub o e.1), f.separate (base_sub o e.2.1),
    f.separate (base_sub o e.2.2)⟩

def Fits (mode : Op) (a b : Finset Ω) : Prop :=
  (mode = .tie → a = b) ∧ (mode = .conflict → Disjoint a b)

theorem fits : Fits o (f.colors H) (f.colors V) := by
  constructor
  · rintro rfl
    exact third n (f.size _) (f.size _) (f.size 162) (f.size 163)
      (f.separate (by decide +kernel)) (f.separate (by decide +kernel))
      (f.separate (by decide +kernel)) (f.separate (by decide +kernel))
      (f.separate (by decide +kernel))
  · rintro rfl
    exact f.separate (by decide +kernel)

end FracDenom.Board.Tile
