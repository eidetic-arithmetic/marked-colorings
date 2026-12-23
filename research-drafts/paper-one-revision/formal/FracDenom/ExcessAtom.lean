/-
At excess one, absence of a single alternating word excludes
every nontrivial decomposition, even after recoloring away
from the marks.
-/
import FracDenom.ExcessFinite

open Finset SimpleGraph
namespace FracDenom.Excess
open Tables Tables.Across

variable {V M Ω : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V} {s : V → Bool} {a : M → V}
    {k t : ℕ} {i j : V} {x u v : Record M}

omit [Fintype V] [DecidableEq V] in
theorem along_edge (hs : Alternates G s) {F : Fold G Ω k}
    (hn : Fintype.card Ω = 2*k) (he : G.Adj i j) :
    turn s F.colors i = turn s F.colors j := by
  have hm := missed (d := 0) F (by simpa using hn) he
  have ht := hs he
  ext o
  have hh := edge_flip F he (x := o) (by simp [card_eq_zero.mp hm])
  cases hi : s i <;> cases hj : s j <;> simp [turn,hi,hj,hh] at ht ⊢

omit [Fintype V] [DecidableEq V] in
theorem constant (hg : G.Connected) (hs : Alternates G s) {F : Fold G Ω k}
    (hn : Fintype.card Ω = 2*k) (i j : V) : turn s F.colors i = turn s F.colors j := by
  obtain ⟨p⟩ := hg.preconnected i j
  induction p with
  | nil => rfl
  | cons e _ ih => exact (along_edge hs hn e).trans ih

omit [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M] in
theorem pattern (s : V → Bool) (F : Fold G Ω k) (a : M → V) (o : Ω) :
    membership (F.colors ∘ a) o = s ∘ a ↔ ∀ i, o ∈ turn s F.colors (a i) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  cases h : s (a i) <;> simp [membership,turn,h]

theorem positive_word (hg : G.Connected) (hs : Alternates G s) (hx : x ∈ laws G a)
    (hn : Across.size x = 2*x.1) (hp : 0 < x.1) : 0 < x.2 (s ∘ a) := by
  obtain ⟨W,w,d,F,hw,hz⟩ := Across.mem.mp hx
  obtain ⟨i⟩ := hg.nonempty
  have he := hw.trans hn
  have hh := (turn_fold (d := 0) F (by simpa) hs).size i
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (turn s F.colors i).card by rw [hh]; split <;> omega)
  rw [data_of_fold] at hz
  rw [← hz]
  apply card_pos.mpr
  exact ⟨o,mem_filter.mpr ⟨mem_univ _,(pattern ..).mpr
    (fun j => by rw [constant hg hs he (a j) i]; exact ho)⟩⟩

theorem vanishes (hg : G.Connected) (hs : Alternates G s) (hx : x ∈ laws G a)
    (hn : Across.size x = 2*x.1) (hp : x.2 (s ∘ a) = 0) : x = 0 := by
  have he : x.1 = 0 := by
    by_contra! h
    exact (positive_word hg hs hx hn (by omega)).ne' hp
  rw [he,mul_zero] at hn
  refine Prod.ext he (funext fun b => Nat.eq_zero_of_le_zero ?_)
  exact (single_le_sum (f := x.2) (by intros; omega) (mem_univ b)).trans_eq hn

def Atom (D : AddSubmonoid (Record M)) (x : Record M) :=
  x ∈ D ∧ x ≠ 0 ∧ ∀ u ∈ D, ∀ v ∈ D, u+v = x → u = 0 ∨ v = 0

theorem atom (hg : G.Connected) (he : G.Adj i j) (hs : Alternates G s) (hx : x ∈ laws G a)
    (hn : Across.size x = 2*x.1+1) (hp : x.2 (s ∘ a) = 0) : Atom (laws G a) x := by
  refine ⟨hx,fun h => by simp [h,Across.size] at hn,?_⟩
  rintro u hu v hv rfl
  have h₁ := Two.edge_lower he (fold_of_record hu)
  have h₂ := Two.edge_lower he (fold_of_record hv)
  rw [show Across.size (u+v) = Across.size u + Across.size v by
    simp [Across.size,sum_add_distrib],Prod.fst_add] at hn
  change u.2 (s ∘ a)+v.2 (s ∘ a) = 0 at hp
  rcases le_or_gt (Across.size u) (2*u.1) with h|h
  · exact .inl (vanishes hg hs hu (by omega) (by omega))
  exact .inr (vanishes hg hs hv (by omega) (by omega))

theorem atom_limit [Fintype G.edgeSet] (hg : G.Connected) (he : G.Adj i j)
    (hr : G.edgeFinset.card+1 ≤ Fintype.card V+t) (hx : Atom (laws G a) x) :
    Short (limit (Fintype.card V) (Fintype.card M)) (bound t (Fintype.card M)) x := by
  let S := {u ∈ laws G a | Short (limit (Fintype.card V) (Fintype.card M)) (bound t (Fintype.card M)) u}
  have hh : x ∈ AddSubmonoid.closure S := (finite_generators hg he hr a).symm ▸ hx.1
  suffices h : ∀ y ∈ AddSubmonoid.closure S, y = x → y ∈ S from (h x hh rfl).2
  intro y hy
  induction hy using AddSubmonoid.closure_induction with
  | mem z hz => exact fun _ => hz
  | zero => exact fun h => (hx.2.1 h.symm).elim
  | add u v hu hv ih jh =>
    have hl : AddSubmonoid.closure S ≤ laws G a := (finite_generators hg he hr a).le
    intro h
    rcases hx.2.2 u (hl hu) v (hl hv) h with rfl|rfl
    · rw [zero_add] at h ⊢
      exact jh h
    rw [add_zero] at h ⊢
    exact ih h

end FracDenom.Excess
