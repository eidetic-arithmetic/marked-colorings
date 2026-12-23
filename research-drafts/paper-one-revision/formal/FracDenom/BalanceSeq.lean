/-
The graph on unprocessed pairs. Its extra graph S can be kept
through every operation, even when some pairs occur repeatedly.
-/
import FracDenom.BalanceUnit
import FracDenom.DyadCorner

open SimpleGraph
namespace FracDenom.Balance

variable {scl : ℕ}
open Excess

variable {V W : Type} {L : List (Request V)} {r : Request V}
    {Ω : Type} [DecidableEq Ω] {k m : ℕ} {b : Bool}

def pending (L : List (Request V)) (S : SimpleGraph V) :=
  L.foldr (fun r H => H ⊔ edge r.a r.b) S

def Proper (scl : ℕ) (L : List (Request V)) := ∀ r ∈ L, r.limit scl ∧ r.a ≠ r.b

theorem pending_cons (S : SimpleGraph V) : pending (r::L) S = pending L S ⊔ edge r.a r.b := rfl

theorem pending_iff (S : SimpleGraph V) (x y : V) :
    (pending L S).Adj x y ↔ S.Adj x y ∨ (x ≠ y ∧ Connects L x y) := by
  induction L with
  | nil => simp [Connects,pending]
  | cons r L ih =>
    rw [pending_cons,sup_adj,ih,edge_adj]
    have h : Connects (r::L) x y ↔ r.joins x y ∨ Connects L x y := by
      simp only [Connects,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [h]
    unfold Request.joins
    tauto

theorem Proper.map (h : Proper scl L) (f : V ↪ W) : Proper scl (L.map (Request.map f)) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact ⟨(h s hs).1,f.injective.ne (h s hs).2⟩

theorem Proper.pending_map (h : Proper scl L) (f : V ↪ W) (S : SimpleGraph V) :
    pending (L.map (Request.map f)) (S.map f) = (pending L S).map f := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.map_cons,pending_cons,pending_cons,map_sup_edge _ _ (h r (List.mem_cons_self ..)).2,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    rfl

theorem reads_map (f : V → W) (F : W → State Ω k) :
    Reads (L.map (Request.map f)) b m F ↔ Reads L b m (F ∘ f) := by
  simp only [Reads,List.forall_mem_map]
  rfl

theorem reads_cons (F : V → State Ω k) :
    Reads (r::L) b m F ↔ Checks r.test b m (F r.a) (F r.b) ∧ Reads L b m F := by
  simp only [Reads,List.forall_mem_cons]
  rfl

variable [DecidableEq V] [DecidableEq W]

theorem load_at (f : V → W) (x : V) (y : W)
    (h : ∀ r ∈ L, (y = f r.a ↔ x = r.a) ∧ (y = f r.b ↔ x = r.b)) :
    load (L.map (Request.map f)) y = load L x := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.map_cons,load_cons,load_cons,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    obtain ⟨a,b⟩ := h r (List.mem_cons_self ..)
    simp only [Request.use,Request.map,a,b]

theorem load_map (f : V ↪ W) (x : V) :
    load (L.map (Request.map f)) (f x) = load L x :=
  load_at f x _ (fun _ _ => ⟨f.injective.eq_iff,f.injective.eq_iff⟩)

omit [DecidableEq V] in
theorem load_out (f : V ↪ W) (y : W) (hy : ∀ x, f x ≠ y) :
    load (L.map (Request.map f)) y = 0 := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.map_cons,load_cons,ih]
    simp [Request.use,Request.map,(hy _).symm]

end FracDenom.Balance
