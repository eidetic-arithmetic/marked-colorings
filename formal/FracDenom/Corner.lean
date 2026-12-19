/-
The graph of a binary corner. Contract the agreeing marks to the anchor,
and add edges to all remaining marks. Keep unused vertices as isolates.
-/
import FracDenom.FoldBound

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I Ω : Type} {G : SimpleGraph V} {a : V} {b : I → V} {s n : ℕ}

structure FreeMarks (G : SimpleGraph V) (a : V) (b : I → V) : Prop where
  inj : Function.Injective b
  away : ∀ i, ¬ Touch G (b i) a
  apart : ∀ i j, ¬ G.Adj (b i) (b j)

theorem Ports.free (h : Ports G a b) : FreeMarks G a b := by
  refine ⟨h.injective,h.away,fun i j e => ?_⟩
  exact h.apart (fun h => e.ne (congrArg b h)) (Or.inl rfl) (Or.inl rfl) (Or.inr e)

namespace Corner
noncomputable section
open Classical
variable (G a b) (u : I → Bool)

def counts (s : ℕ) (i : I) := if u i then s else 0
def contract (x : V) : V := if ∃ i, b i = x ∧ u i = true then a else x

def Rel (x y : V) : Prop :=
  (∃ p q, G.Adj p q ∧ contract a b u p = x ∧ contract a b u q = y) ∨
  (x = a ∧ ∃ i, u i = false ∧ b i = y)

def graph := SimpleGraph.fromRel (Rel G a b u)

variable {G a b u}

lemma anchor : contract a b u a = a := by simp [contract]

lemma yes {i : I} (hi : u i = true) : contract a b u (b i) = a :=
  ite_eq_left ⟨i,rfl,hi⟩

lemma no (h : FreeMarks G a b) {i : I} (hi : u i = false) :
    contract a b u (b i) = b i := by
  apply ite_eq_right; rintro ⟨j,hj,h'⟩
  rw [h.inj hj,hi] at h'
  contradiction

lemma hom (h : FreeMarks G a b) {x y : V} (e : G.Adj x y) :
    (graph G a b u).Adj (contract a b u x) (contract a b u y) := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_,Or.inl (Or.inl ⟨x,y,e,rfl,rfl⟩)⟩
  unfold contract
  split <;> split
  · next hx hy =>
      obtain ⟨i,rfl,_⟩ := hx
      obtain ⟨j,rfl,_⟩ := hy
      exact (h.apart i j e).elim
  · next hx _ =>
      obtain ⟨i,rfl,_⟩ := hx
      rintro rfl; exact h.away i (Or.inr e)
  · next _ hy =>
      obtain ⟨j,rfl,_⟩ := hy
      rintro rfl; exact h.away j (Or.inr e.symm)
  · exact e.ne

lemma veto (h : FreeMarks G a b) {i : I} (hi : u i = false) :
    (graph G a b u).Adj a (b i) :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun hx => h.away i (Or.inl hx.symm),
    Or.inl (Or.inr ⟨rfl,i,hi,rfl⟩)⟩

variable [DecidableEq Ω] [Fintype Ω]

lemma merge (f : Fold G Ω s) (hf : ∀ i, f.joint a (b i) = counts u s i) (x : V) :
    f.colors (contract a b u x) = f.colors x := by
  unfold contract; split
  · next hx =>
      obtain ⟨i,rfl,hi⟩ := hx
      apply f.joint_full.mp; simpa [counts,hi] using hf i
  · rfl

lemma sep (f : Fold G Ω s) (hf : ∀ i, f.joint a (b i) = counts u s i)
    {x y : V} (he : Rel G a b u x y) : Disjoint (f.colors x) (f.colors y) := by
  rcases he with ⟨p,q,e,rfl,rfl⟩ | ⟨rfl,i,hi,rfl⟩
  · rw [merge f hf,merge f hf]; exact f.separate e
  · apply f.joint_zero.mp; simpa [counts,hi] using hf i

def push (f : Fold G Ω s) (hf : ∀ i, f.joint a (b i) = counts u s i) :
    Fold (graph G a b u) Ω s where
  colors := f.colors
  size := f.size
  separate _ _ e := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp e).2 with hr | hr
    · exact sep f hf hr
    · exact (sep f hf hr).symm

lemma pull (h : FreeMarks G a b) (f : Fold (graph G a b u) Ω s) (i : I) :
    (f.pull (contract a b u) (fun _ _ => hom h)).joint a (b i) = counts u s i := by
  cases hi : u i
  · rw [counts,hi,ite_eq_right (by decide),Fold.joint_zero]
    change Disjoint (f.colors (contract a b u a)) (f.colors (contract a b u (b i)))
    rw [anchor,no h hi]; exact f.separate (veto h hi)
  · rw [counts,hi,ite_eq_left rfl,Fold.joint_full]
    change f.colors (contract a b u a) = f.colors (contract a b u (b i))
    rw [anchor,yes hi]

/-- Every corner at every palette is an ordinary fold problem. -/
theorem occurs_iff (h : FreeMarks G a b) (u : I → Bool) (s n : ℕ) :
    Occurs G a b s n (counts u s) ↔ HasFold (graph G a b u) s n := by
  constructor
  · rintro ⟨A,j,k,f,hn,hf⟩
    exact ⟨A,j,hn,⟨push f hf⟩⟩
  · rintro ⟨A,j,hn,⟨f⟩⟩
    exact ⟨A,j,Classical.decEq _,_,hn,pull h f⟩


lemma counts_le (u : I → Bool) (s : ℕ) (i : I) : counts u s i ≤ s := by
  unfold counts; split <;> omega

end
end Corner

theorem OpenBox.free {L : ℕ} (h : OpenBox G a b L) (hL : 0 < L) : FreeMarks G a b := by
  classical
  obtain ⟨Ω,j,k,f,-,hf⟩ := h 1 le_rfl hL (fun _ => 1) (fun _ => le_rfl)
  have ident (i) : f.colors a = f.colors (b i) := f.joint_full.mp (hf i)
  have hna {x y} (e : G.Adj x y) (he : f.colors x = f.colors y) : False := by
    have hz := (f.joint_zero.mpr (f.separate e)).symm.trans (f.joint_full.mpr he)
    contradiction
  refine ⟨?_,fun i he => ?_,fun i l e => hna e ((ident i).symm.trans (ident l))⟩
  · intro i l hi
    obtain ⟨A,_,_,g,-,hg⟩ := h 1 le_rfl hL (fun x => if x = i then 1 else 0)
      (fun _ => by split <;> omega)
    have hc := hg i
    rw [hi,hg] at hc
    by_contra hn
    simp [Ne.symm hn] at hc
  · rcases he with he | he
    · obtain ⟨A,_,_,g,-,hg⟩ := h 1 le_rfl hL (fun _ => 0) (fun _ => by omega)
      have hc := hg i
      simp [he,Fold.joint,g.size] at hc
    · exact hna he (ident i).symm

namespace Corner
variable [Fintype V] [DecidableEq V]
noncomputable section

def rate (G : SimpleGraph V) (a : V) (b : I → V) (u : I → Bool) :=
  fracChromaticNumber (graph G a b u)

lemma tight_block (h : FreeMarks G a b) (u : I → Bool) :
    ∃ d n : ℕ, 0 < d ∧ Occurs G a b d n (counts u d) ∧
      (n : ℝ) = rate G a b u * d ∧ d^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨d,hd,⟨n,hn,he⟩,hb⟩ := small_tight_fold (graph G a b u)
  exact ⟨d,n,hd,(occurs_iff h u d n).mpr hn,he,hb⟩

theorem le_rate (h : FreeMarks G a b) (u : I → Bool) :
    fracChromaticNumber G ≤ rate G a b u := by
  obtain ⟨d,n,hd,⟨Ω,j,_,f,hΩ,-⟩,he,-⟩ := tight_block h u
  refine (HasFold.ratio (G := G) ⟨Ω,j,hΩ,⟨f⟩⟩ hd).trans_eq ?_
  exact (div_eq_iff (by positivity)).mpr he

lemma price (h : FreeMarks G a b) {u : I → Bool} (hs : 0 < s)
    (ho : Occurs G a b s n (counts u s)) : rate G a b u * s ≤ (n : ℝ) :=
  (le_div_iff₀ (by positivity)).mp (((occurs_iff h _ _ _).mp ho).ratio hs)

def point (u : I → Bool) (i : I) : ℝ := if u i then 1 else 0

theorem realize (h : FreeMarks G a b) {u : I → Bool} (hr : rate G a b u = 3) :
    ∃ f : FracColoring G, f.weight = 3 ∧ ∀ i, eventMass f.w {a} {b i} = point u i := by
  obtain ⟨d,n,hd,ho,he,-⟩ := tight_block h u
  rw [hr] at he
  obtain rfl : n = 3*d := by exact_mod_cast he
  obtain ⟨l,hl⟩ := ho.toInt
  refine ⟨l.toFrac hd,by rw [IntColoring.toFrac_weight]; norm_num,fun i => ?_⟩
  rw [IntColoring.toFrac_event,hl]
  cases hi : u i <;> simp [counts,point,hi,hd.ne']

theorem gap (h : FreeMarks G a b) (hχ : fracChromaticNumber G = 3) {u : I → Bool}
    (hm : ¬ ∃ f : FracColoring G, f.weight = 3 ∧ ∀ i, eventMass f.w {a} {b i} = point u i) :
    3 < rate G a b u :=
  lt_of_le_of_ne (hχ ▸ le_rate h u) (fun he => hm (realize h he.symm))

theorem lower_bound (h : FreeMarks G a b) (hχ : fracChromaticNumber G = 3) {u : I → Bool}
    (hm : ¬ ∃ f : FracColoring G, f.weight = 3 ∧ ∀ i, eventMass f.w {a} {b i} = point u i)
    (hs : 0 < s) (ho : Occurs G a b s (3*s+1) (counts u s)) :
    s^2 ≤ Fintype.card V ^ Fintype.card V :=
  gap_bound (G := graph G a b u) hs (gap h hχ hm)
    (HasFold.one_upper hs ((occurs_iff h u s _).mp ho))

end
end Corner

theorem OpenBox.bound [Fintype V] [DecidableEq V] (h : OpenBox G a b s) (hs : 0 < s)
    (hχ : fracChromaticNumber G = 3) {u : I → Bool}
    (hm : ¬ ∃ f : FracColoring G, f.weight = 3 ∧
      ∀ i, eventMass f.w {a} {b i} = Corner.point u i) :
    s^2 ≤ Fintype.card V ^ Fintype.card V :=
  Corner.lower_bound (h.free hs) hχ hm hs (h s hs le_rfl _ (Corner.counts_le u s))

end FracDenom
