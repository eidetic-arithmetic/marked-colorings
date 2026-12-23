/-
A request is either an overlap test or a four-edge path. The latter
puts no condition on a coloring and keeps an edge of the underlying
triangulation connected after substitution.
-/
import FracDenom.BalanceGrow
import FracDenom.ScaleRule

noncomputable section
namespace FracDenom.Balance

variable {scl : ℕ}
open Excess Halves

structure Request (V : Type) where
  a : V
  b : V
  test : Option Test

variable {V W : Type} {a b p : V} {Ω : Type} [DecidableEq Ω]
    {k m : ℕ} {L M : List (Request V)}

def Request.map (f : V → W) (r : Request V) : Request W := ⟨f r.a,f r.b,r.test⟩
def Request.limit (r : Request V) (scl : ℕ) := ∀ t, r.test = some t → t.cost ≤ (3*scl)
def Request.joins (r : Request V) (x y : V) :=
  (r.a = x ∧ r.b = y) ∨ (r.a = y ∧ r.b = x)
def Request.check (r : Request V) (b : Bool) (m : ℕ) (F : V → State Ω k) :=
  ∀ t, r.test = some t → t.check b m (F r.a) (F r.b)

def Reads (L : List (Request V)) (b : Bool) (m : ℕ) (F : V → State Ω k) :=
  ∀ r ∈ L, r.check b m F

theorem reads_append {b : Bool} {F : V → State Ω k} :
    Reads (L++M) b m F ↔ Reads L b m F ∧ Reads M b m F := by
  simp only [Reads,List.forall_mem_append]

theorem Reads.congr {b : Bool} {F G : V → State Ω k} (h : Reads L b m F)
    (e : ∀ r ∈ L, G r.a = F r.a ∧ G r.b = F r.b) : Reads L b m G := by
  intro r hr t ht
  rw [(e r hr).1,(e r hr).2]
  exact h r hr t ht

def Connects (L : List (Request V)) (x y : V) := ∃ r ∈ L, r.joins x y

theorem connects_append : Connects (L++M) a b ↔ Connects L a b ∨ Connects M a b := by
  simp only [Connects,List.mem_append]
  constructor
  · rintro ⟨r,h|h,g⟩
    · exact .inl ⟨r,h,g⟩
    exact .inr ⟨r,h,g⟩
  rintro (⟨r,h,g⟩|⟨r,h,g⟩)
  · exact ⟨r,.inl h,g⟩
  exact ⟨r,.inr h,g⟩

variable [DecidableEq V]

def Request.use (r : Request V) (p : V) : ℕ := if p = r.a ∨ p = r.b then 1 else 0
def load (L : List (Request V)) (p : V) := (L.map (fun r => r.use p)).sum

theorem load_append : load (L++M) p = load L p + load M p := by simp [load]

theorem load_cons (r : Request V) : load (r::L) p = r.use p + load L p := by simp [load]

theorem Request.use_le (r : Request V) (p : V) : r.use p ≤ 1 := by
  unfold use; split <;> decide

abbrev Tasks := List (Request Point)

structure Fits (scl : ℕ) (B : Board) (E : Tasks) : Prop where
  ok : ∀ r ∈ E, r.limit scl ∧ r.a ≠ r.b ∧ B.D.Holds r.a r.b

variable {B C D : Board} {E F : Tasks} {x y z w : Point}

theorem Fits.mem (h : Fits scl B E) (r) (hr : r ∈ E) : r.a ∈ B.pts ∧ r.b ∈ B.pts := by
  obtain ⟨i,ha,hb⟩ := (h.ok r hr).2.2
  exact ⟨(B.mem _).mpr ⟨i,ha,ha⟩,(B.mem _).mpr ⟨i,hb,hb⟩⟩

theorem Fits.grow (h : Fits scl B E) (g : B.Inc C) : Fits scl C E :=
  ⟨fun r hr => ⟨(h.ok r hr).1,(h.ok r hr).2.1,g.keep (h.ok r hr).2.2⟩⟩

theorem Fits.append (h : Fits scl B E) (g : Fits scl B F) : Fits scl B (E++F) :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.ok r) (g.ok r)⟩

theorem Fits.outside (h : Fits scl B E) (hw : w ∉ B.pts) : load E w = 0 := by
  induction E with
  | nil => rfl
  | cons r E ih =>
    obtain ⟨ha,hb⟩ := h.mem r (List.mem_cons_self ..)
    have he : r.use w = 0 :=
      ite_eq_right (fun hg => hw (hg.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)))
    rw [load_cons,he,zero_add]
    exact ih ⟨fun s hs => h.ok s (List.mem_cons_of_mem _ hs)⟩

structure Built (scl : ℕ) (B C : Board) (E : Tasks) (n : ℕ) : Prop where
  inc : B.Inc C
  fits : Fits scl C E
  count : C.pts.card ≤ B.pts.card + n
  length : E.length ≤ 3*n
  edges : ∀ ⦃p q⦄, C.D.Holds p q → p ≠ q → B.D.Holds p q ∨ Connects E p q

theorem Built.next {i j : ℕ} (h : Built scl B C E i) (g : Built scl C D F j) :
    Built scl B D (E++F) (i+j) := by
  refine ⟨h.inc.trans g.inc,(h.fits.grow g.inc).append g.fits,?_,?_,?_⟩
  · have := h.count; have := g.count; omega
  · rw [List.length_append]; have := h.length; have := g.length; omega
  intro p q hpq e
  rw [connects_append]
  rcases g.edges hpq e with a|a
  · exact (h.edges a e).imp_right Or.inl
  exact .inr (.inr a)

theorem Built.grow {i j : ℕ} (h : Built scl B C E i) (hij : i ≤ j) : Built scl B C E j :=
  ⟨h.inc,h.fits,h.count.trans (Nat.add_le_add_left hij _),
    h.length.trans (Nat.mul_le_mul_left _ hij),h.edges⟩

def star (x y z w : Point) : Tasks := [⟨x,w,none⟩,⟨y,w,none⟩,⟨z,w,none⟩]

theorem Added.star {f : Face x y z} (a : Added B C f) :
    Built scl B C (Balance.star x y z (center x y z)) 1 := by
  refine ⟨a.inc,⟨?_⟩,by rw [a.eq]; exact Finset.card_insert_le ..,by simp [Balance.star],?_⟩
  · intro r h
    simp only [Balance.star,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨by simp [Request.limit],f.one.turn.ne,
        a.one.holds (.inl rfl) (.inr (.inr rfl))⟩
    · exact ⟨by simp [Request.limit],f.one.swap.turn.ne,
        a.one.holds (.inr (.inl rfl)) (.inr (.inr rfl))⟩
    exact ⟨by simp [Request.limit],f.two.swap.turn.ne,
      a.two.holds (.inr (.inl rfl)) (.inr (.inr rfl))⟩
  intro p q g h
  rcases a.fans g with t|t
  · exact .inl t
  right
  simp only [Connects,Balance.star,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp,exists_eq_left,Request.joins]
  rcases t with ⟨rfl,(rfl|rfl|rfl)|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;> first | contradiction | simp

end FracDenom.Balance
