/-
Independent paths with prescribed images of their old endpoints.
The edge orientation only fixes the numbering of the new vertices.
-/
import FracDenom.ExcessLine

open SimpleGraph
namespace FracDenom.Stretch
open Excess
open Ladder (Trip)
noncomputable section

variable {V A : Type} {G : SimpleGraph V} {i j t n : ℕ}

abbrev Vertex (G : SimpleGraph V) (t : ℕ) := V ⊕ (G.edgeSet × Fin (t-1))

theorem orient (e : G.edgeSet) : ∃ p : V × V, s(p.1,p.2) = e.val := by
  obtain ⟨z,hz⟩ := e
  change ∃ p : V × V, s(p.1,p.2) = z
  induction z using Sym2.inductionOn with
  | _ a b => exact ⟨(a,b),rfl⟩

def ends (e : G.edgeSet) := Classical.choose (orient e)
def left (e : G.edgeSet) := (ends e).1
def right (e : G.edgeSet) := (ends e).2

theorem pair (e : G.edgeSet) : s(left e,right e) = e.val := Classical.choose_spec (orient e)

theorem edge (e : G.edgeSet) : G.Adj (left e) (right e) := by
  change s(left e,right e) ∈ G.edgeSet
  rw [pair]; exact e.property

def road (t : ℕ) (e : G.edgeSet) (i : ℕ) : Vertex G t :=
  if hi : i = 0 then .inl (left e)
  else if hu : i < t then .inr (e,⟨i-1,by omega⟩)
  else .inl (right e)

theorem start (t : ℕ) (e : G.edgeSet) : road t e 0 = .inl (left e) := by simp [road]

theorem finish (ht : 0 < t) (e : G.edgeSet) : road t e t = .inl (right e) := by
  simp [road,ht.ne']

theorem different (e : G.edgeSet) (hi : i < t) : road t e i ≠ road t e (i+1) := by
  have he := (edge e).ne
  unfold road
  split_ifs <;> simp [he] <;> omega

def graph (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Vertex G t) where
  Adj x y := ∃ (e : G.edgeSet) (i : ℕ), i < t ∧
    (x = road t e i ∧ y = road t e (i+1) ∨ y = road t e i ∧ x = road t e (i+1))
  symm := ⟨by rintro x y ⟨e,i,hi,h⟩; exact ⟨e,i,hi,h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨e,i,hi,h|h⟩ <;> exact different e hi (h.1.symm.trans h.2)⟩

theorem linked (e : G.edgeSet) (hi : i < t) :
    (graph G t).Adj (road t e i) (road t e (i+1)) := ⟨e,i,hi,Or.inl ⟨rfl,rfl⟩⟩

theorem size [Fintype V] [Fintype G.edgeSet] (t : ℕ) :
    Fintype.card (Vertex G t) = Fintype.card V + G.edgeFinset.card*(t-1) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,edgeFinset_card]

variable {R : A → A → Prop} {x y : A}

theorem flatten : Trip (Trip R t) n x y ↔ Trip R (n*t) x y := by
  induction n generalizing x with
  | zero => simp [Trip]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*t) t]
    constructor
    · rintro ⟨f,rfl,rfl,h⟩
      exact (h 0 (by omega)).append (ih.mp ⟨fun i => f (i+1),rfl,rfl,fun i h' => h _ (by omega)⟩)
    intro h
    obtain ⟨z,hx,hy⟩ := cut h
    exact Trip.cons hx (ih.mpr hy)

variable (hs : ∀ x y, R x y → R y x)
include hs

theorem restrict (ht : 0 < t) {f : Vertex G t → A}
    (hf : ∀ ⦃i j⦄, (graph G t).Adj i j → R (f i) (f j))
    {v w : V} (e : G.Adj v w) : Trip R t (f (.inl v)) (f (.inl w)) := by
  let a : G.edgeSet := ⟨s(v,w),e⟩
  have h : Trip R t (f (.inl (left a))) (f (.inl (right a))) :=
    ⟨fun i => f (road t a i),congrArg f (start t a),congrArg f (finish ht a),fun i h => hf (linked a h)⟩
  rcases Sym2.eq_iff.mp (show s(left a,right a) = s(v,w) from pair a) with
      ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rwa [h₁,h₂] at h
  rw [h₁,h₂] at h; exact backwards hs h

theorem extend (t : ℕ) (f : V → A) (hf : ∀ ⦃i j⦄, G.Adj i j → Trip R t (f i) (f j)) :
    ∃ g : Vertex G t → A, (∀ ⦃i j⦄, (graph G t).Adj i j → R (g i) (g j)) ∧
      ∀ v, g (.inl v) = f v := by
  have hw (e : G.edgeSet) : Trip R t (f (left e)) (f (right e)) := hf (edge e)
  unfold Trip at hw
  choose p hp hq he using hw
  let g : Vertex G t → A := Sum.elim f fun a => p a.1 (a.2.val+1)
  have ha (e : G.edgeSet) (i : ℕ) (hi : i ≤ t) : g (road t e i) = p e i := by
    unfold road
    split
    · subst i; exact (hp e).symm
    split
    · change p e (i-1+1) = _
      rw [Nat.sub_add_cancel (by omega)]
    rw [show i = t by omega]
    exact (hq e).symm
  refine ⟨g,?_,fun _ => rfl⟩
  rintro i j ⟨e,k,hk,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    rw [ha e _ hk.le,ha e _ hk]
  · exact he e _ hk
  exact hs _ _ (he e _ hk)

end
end FracDenom.Stretch
