/-
Use the two arcs of a polygon both to force a specified pair of
marks and to check that a shortest odd polygon has no chords.
-/
import FracDenom.TwoCost

open SimpleGraph hiding cycleGraph
open scoped Fin.NatCast
namespace FracDenom.Two

open FracDenom.CliqueSumOuterplanar (HasPolygon cycleGraph)
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n] {r z : ℕ}

theorem advance (f : Fin n → V) (h : ∀ i, G.Adj (f i) (f (i+1)))
    (i : Fin n) (t : ℕ) : ∃ p : G.Walk (f i) (f (i+(t:Fin n))), p.length = t := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    obtain ⟨p,hp⟩ := ih (i+1)
    have he : i + ((t+1:ℕ):Fin n) = i+1+(t:Fin n) := by rw [Nat.cast_succ,add_comm (t:Fin n),add_assoc]
    rw [he]
    exact ⟨Walk.cons (h i) p,by simp [hp]⟩

theorem both_arcs (f : Fin n → V) (h : ∀ i, G.Adj (f i) (f (i+1)))
    {i j : Fin n} {a b : ℕ} (ha : j = i+(a:Fin n)) (hb : a+b = n) :
    (∃ p : G.Walk (f i) (f j), p.length = a) ∧ ∃ p : G.Walk (f j) (f i), p.length = b := by
  have he : j + (b:Fin n) = i := by
    rw [ha,add_assoc,← Nat.cast_add,hb]
    simp
  exact ⟨by rw [ha]; exact advance f h i a,by have ht := advance f h j b; rwa [he] at ht⟩

theorem step_cycle (hn : 1 < n) (i : Fin n) : (cycleGraph n).Adj i (i+1) := by
  have hone : (1 : Fin n) ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    change 1 % n = 0 at this
    rw [Nat.mod_eq_of_lt hn] at this; omega
  exact ⟨fun he => hone (add_left_cancel (he.symm.trans (add_zero i).symm)),Or.inl rfl⟩

theorem cycle_arcs (hr : 0 < r) (hz : z ≤ r) (i : Fin (2*r+1)) :
    Arcs (cycleGraph (2*r+1)) i (i+((2*(r-z):ℕ):Fin (2*r+1))) r z := by
  obtain ⟨he,⟨p,hp⟩⟩ := both_arcs (n := 2*r+1) (G := cycleGraph (2*r+1))
    id (step_cycle (by omega)) (i := i) (a := 2*(r-z)) (b := 2*z+1) rfl (by omega)
  exact ⟨he,p.reverse,by simpa using hp⟩

theorem First.induced (h : First G r) (f : Fin (2*r+1) → V)
    (hf : ∀ ⦃i j⦄, (cycleGraph (2*r+1)).Adj i j → G.Adj (f i) (f j))
    {i j : Fin (2*r+1)} (he : G.Adj (f i) (f j)) :
    (cycleGraph (2*r+1)).Adj i j := by
  have hi : i ≠ j := fun e => he.ne (congrArg f e)
  let a := (j-i).val
  let b := (2*r+1)-a
  have ha : a < 2*r+1 := Fin.isLt _
  have hb : a+b = 2*r+1 := Nat.add_sub_of_le ha.le
  have hx : j = i+(a:Fin (2*r+1)) := by simp [a]
  have hy : i = j+(b:Fin (2*r+1)) := by
    rw [hx,add_assoc,← Nat.cast_add,hb]; simp
  refine ⟨hi,?_⟩
  by_cases h₁ : a = 1
  · left; simpa [h₁] using hx
  by_cases h₂ : b = 1
  · right; simpa [h₂] using hy
  have h₃ : a ≠ 0 := fun hz => hi (by simpa [hz] using hx.symm)
  have hr := h.pos
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := both_arcs f (fun i => hf (step_cycle (by omega) i)) hx hb
  have hs := h.short (Walk.cons he.symm p) (by rw [Walk.length_cons]; omega)
  have ht := h.short (Walk.cons he q) (by rw [Walk.length_cons]; omega)
  rw [Walk.length_cons] at hs ht
  omega

theorem ConstantEvent.equality [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    (h : ConstantEvent G E z r) (hr : 1 < r) (hz : z.Coprime r) (hG : TreewidthLE G 2)
    (hN : Fintype.card V = 2*r+1) : Nonempty (cycleGraph (2*r+1) ≃g G) := by
  obtain ⟨m,hf,hd,hs⟩ := h.witness hr hz hG
  have := Nat.le_of_dvd hf.pos hd
  obtain rfl : m = r := by omega
  obtain ⟨f,hi,he⟩ := hf.polygon
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by rw [Fintype.card_fin,hN]⟩
  exact ⟨⟨Equiv.ofBijective f hb,fun {i j} => ⟨hf.induced f he,fun h => he h⟩⟩⟩

end FracDenom.Two
