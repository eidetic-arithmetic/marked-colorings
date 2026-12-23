/-
Compile a list of tests, preserving all assignments at the old
vertices and counting incidences at the two ends of each test.
-/
import FracDenom.BalanceSeq

open SimpleGraph
namespace FracDenom.Balance

variable {scl : ℕ}
open Excess
open Seam (Valid)
open Dyad (deg Carry)

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U] [DecidableEq V]
  [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {f : V ↪ W} {g : W ↪ U} {L : List (Request V)} {r : Request V}

structure Batch (scl : ℕ) (G : SimpleGraph V) (L : List (Request V)) (H : SimpleGraph W) (f : V ↪ W) :
    Prop where
  order : 3 ≤ Fintype.card W
  cost : Fintype.card W ≤ Fintype.card V + unitFee scl*L.length
  layout : ∀ S, Carry (G ⊔ pending L S) (H ⊔ S.map f)
  reflect : ∀ ⦃x y⦄, H.Adj (f x) (f y) → G.Adj x y
  old : ∀ x, deg H (f x) ≤ deg G x + 5*load L x
  new : ∀ w, (∀ x, f x ≠ w) → deg H w ≤ 10
  read : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ F : W → State Ω k, Valid H apart F →
    Valid G apart (F ∘ f) ∧ Reads L false m (F ∘ f)
  fill : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ F : V → State Ω k, Valid G apart F →
    Reads L true m F → ∃ Y : W → State Ω k, Valid H apart Y ∧ ∀ i, Y (f i) = F i

theorem empty_batch (G : SimpleGraph V) (ho : 3 ≤ Fintype.card V) :
    Batch scl G [] G (Function.Embedding.refl V) := by
  refine ⟨ho,by simp,?_,fun _ _ => id,fun i => by simp [load],?_,?_,?_⟩
  · intro S
    have h : S.map (Function.Embedding.refl V) = S := by ext; simp [map_adj]
    rw [h]
    exact ⟨id,id,id⟩
  · exact fun w hw => (hw w rfl).elim
  · exact fun _ _ F hF => ⟨hF,by simp [Reads]⟩
  exact fun _ _ F hF _ => ⟨F,hF,fun _ => rfl⟩

theorem Batch.cons (h : Attach scl G r.a r.b r.test H f) (q : Proper scl L)
    (t : Batch scl H (L.map (Request.map f)) K g) : Batch scl G (r::L) K (f.trans g) := by
  refine ⟨t.order,?_,?_,fun _ _ a => h.degree.reflect (t.reflect a),?_,?_,?_,?_⟩
  · have := h.cost
    have hl := t.cost
    rw [List.length_map] at hl
    rw [List.length_cons,mul_add,mul_one]
    omega
  · intro S
    have a := h.layout (pending L S)
    have c := t.layout (S.map f)
    rw [map_map,q.pending_map f] at c
    rw [pending_cons,← sup_assoc]
    exact a.trans c
  · intro i
    have a := t.old (f i)
    rw [load_map] at a
    rw [Function.Embedding.trans_apply,load_cons]
    unfold Request.use
    split
    · have := h.degree.all i; omega
    next hn =>
      have := h.degree.other i (fun e => hn (.inl e.symm)) (fun e => hn (.inr e.symm))
      omega
  · intro w hw
    by_cases e : ∃ j, g j = w
    · obtain ⟨j,rfl⟩ := e
      have hn : ∀ i, f i ≠ j := fun i e => hw i (congrArg g e)
      have a := t.old j
      rw [load_out f j hn] at a
      have := h.degree.new _ hn
      omega
    exact t.new w (not_exists.mp e)
  · intro Ω _ _ k m hn hk F hF
    obtain ⟨hv,hr⟩ := t.read hn hk F hF
    obtain ⟨h₀,r₀⟩ := h.read hn hk _ hv
    exact ⟨h₀,(reads_cons _).mpr ⟨r₀,(reads_map f (F ∘ g)).mp hr⟩⟩
  intro Ω _ _ k m hn hk F hF hr
  obtain ⟨ha,hb⟩ := (reads_cons _).mp hr
  obtain ⟨P,hP,hp⟩ := h.fill hn hk F hF ha
  have hh := (reads_map f P (L := L) (m := m) (b := true)).mpr
    (hb.congr (fun _ _ => ⟨hp _,hp _⟩))
  obtain ⟨Q,hQ,hq⟩ := t.fill hn hk P hP hh
  exact ⟨Q,hQ,fun i => (hq _).trans (hp i)⟩

theorem batch_aux [Supply scl] (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : List (Request V)) (ho : 3 ≤ Fintype.card V) (h : Proper scl L) (hl : L.length ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (f : V ↪ W), Batch scl G L H f := by
  classical
  induction n generalizing V with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact ⟨_,_,_,_,empty_batch G ho⟩
  | succ n ih =>
    cases L with
    | nil => exact ⟨_,_,_,_,empty_batch G ho⟩
    | cons r L =>
      have q : Proper scl L := fun s hs => h s (List.mem_cons_of_mem _ hs)
      obtain ⟨a,b⟩ := h r (List.mem_cons_self ..)
      obtain ⟨W,i,H,f,t⟩ := Request.attach G ho r a b
      obtain ⟨U,j,K,g,z⟩ := ih H _ t.order (q.map f)
        (by rw [List.length_map]; exact Nat.le_of_succ_le_succ hl)
      exact ⟨U,j,K,f.trans g,Batch.cons t q z⟩

end FracDenom.Balance
