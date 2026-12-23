/-
A finite list of bags, read from right to left. A new bag may
reuse old vertices only when some earlier bag holds all of them.
-/
import FracDenom.SeamBags

open SimpleGraph Finset
namespace FracDenom.Seam

variable {V W : Type} {t : ℕ} {D : Bags V t} {f : W ↪ V}

structure Tracks (D : Bags V t) (f : W ↪ V) (L : List (List W)) : Prop where
  held : ∀ b ∈ L, ∃ i, ∀ x ∈ b, f x ∈ D.bag i
  seen : ∀ i x, f x ∈ D.bag i → x ∈ L.flatten

variable [DecidableEq W] {L : List (List W)}

def ok (t : ℕ) (r : List W) : List (List W) → Bool
  | [] => true
  | b::L => decide (b.length ≤ t+1) &&
    (L++[r]).any (fun c => b.all fun x => decide (x ∈ (L++[r]).flatten → x ∈ c)) && ok t r L

def hits (L : List (List W)) (i j : W) :=
  L.any fun c => decide (i ∈ c ∧ j ∈ c)

theorem Tracks.holds (h : Tracks D f L) {x y : W} (he : hits L x y) :
    D.Holds (f x) (f y) := by
  obtain ⟨c,hc,hi⟩ := List.any_eq_true.mp he
  obtain ⟨i,hi'⟩ := h.held c hc
  obtain ⟨hx,hy⟩ := of_decide_eq_true hi
  exact ⟨i,hi' x hx,hi' y hy⟩

theorem Tracks.add (h : Tracks D f L) {b c : List W} (hb : b.length ≤ t+1)
    (hc : c ∈ L) (ha : ∀ x ∈ b, x ∈ L.flatten → x ∈ c) :
    ∃ E : Bags V t, D.Keeps E ∧ Tracks E f (b::L) := by
  obtain ⟨i,hi⟩ := h.held c hc
  let S := b.toFinset.map f
  have hs : S.card ≤ t+1 := by
    rw [show S = b.toFinset.map f from rfl,card_map]
    exact (List.toFinset_card_le b).trans hb
  have hm (x : W) : f x ∈ S ↔ x ∈ b := (mem_map' f).trans List.mem_toFinset
  have he : ∀ x ∈ S, ∀ j, x ∈ D.bag j → x ∈ D.bag i := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    exact fun j hj => hi _ (ha u (List.mem_toFinset.mp hu) (h.seen j u hj))
  obtain ⟨E,hk,⟨j,hj⟩,ho,hp⟩ := D.grow i S hs he
  refine ⟨E,hk,?_,?_⟩
  · intro s hs'
    rcases List.mem_cons.mp hs' with rfl|g
    · exact ⟨j,fun x hx => hj.symm ▸ (hm x).mpr hx⟩
    obtain ⟨u,hu⟩ := h.held _ g
    obtain ⟨v,hv⟩ := ho u
    exact ⟨v,fun x hx => hv.symm ▸ hu x hx⟩
  · intro u x hx
    rw [List.flatten_cons,List.mem_append]
    rcases hp u with he|⟨v,hv⟩
    · exact .inl ((hm x).mp (he ▸ hx))
    · exact .inr (h.seen v x (hv ▸ hx))

theorem Tracks.expand {r : List W} (h : Tracks D f [r]) (he : ok t r L) :
    ∃ E : Bags V t, D.Keeps E ∧ Tracks E f (L++[r]) := by
  induction L with
  | nil => exact ⟨D,fun _ _ p => p,h⟩
  | cons b L ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at he
    obtain ⟨⟨hb,c,hc,ha⟩,hl⟩ := he
    obtain ⟨Y,hy,hh⟩ := ih hl
    obtain ⟨E,hk,hg⟩ := hh.add hb hc ha
    exact ⟨E,hy.trans hk,hg⟩

omit [DecidableEq W] in
theorem from_list {G : SimpleGraph V} [DecidableEq V] {r : List V} {B : List (List V)}
    (hr : r.length ≤ t+1) (he : ok t r B)
    (hh : ∀ i j, i = j ∨ G.Adj i j → hits (B++[r]) i j) : TreewidthLE G t := by
  let A : Bags V t := Bags.single r.toFinset ((List.toFinset_card_le r).trans hr)
  have h : Tracks A (Function.Embedding.refl V) [r] := by
    constructor
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨(),fun _ hx => List.mem_toFinset.mpr hx⟩
    intro i x hx
    have hm : x ∈ r := List.mem_toFinset.mp hx
    simpa using hm
  obtain ⟨D,_,hD⟩ := h.expand he
  exact Bags.Covers.width (D := D) fun _ _ g => hD.holds (hh _ _ g)

end FracDenom.Seam
