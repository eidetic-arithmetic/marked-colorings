/-
A finite set of palettes suffices to test a response on every palette.
The response may impose arbitrary local conditions on the two classes of
each symbol, and an additive condition on their joint totals.
-/
import FracDenom.TightPart

open Finset SimpleGraph
namespace FracDenom
variable {V W Ω Ω' M : Type} {s t u : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A local class is also defined for graphs without a chosen enumeration. -/
def Fold.supportAt (f : Fold G Ω s) (o : Ω) : Set V := {v | o ∈ f.colors v}

lemma Fold.Part.supportAt [DecidableEq Ω] {f : Fold G Ω s} {S : Finset Ω}
    (h : f.Part S t) (o : S) : h.toFold.supportAt o = f.supportAt o.val := by
  ext v
  exact mem_subtype

/-- One request per input symbol and a total in a specified submonoid. -/
structure PaletteTest (V W M : Type) [AddCommMonoid M] where
  localRel : Set V → Set W → Prop
  score : Set V → Set W → M
  accept : AddSubmonoid M

namespace PaletteTest
variable [AddCommMonoid M] (T : PaletteTest V W M) (H : SimpleGraph W)

def passes [Fintype Ω] (f : Fold G Ω s) : Prop :=
  ∃ g : Fold H Ω s, (∀ o, T.localRel (f.supportAt o) (g.supportAt o)) ∧
    (∑ o, T.score (f.supportAt o) (g.supportAt o)) ∈ T.accept

variable {T H} {f : Fold G Ω s}

lemma empty [Fintype Ω] (x : V) (h : Fintype.card Ω = 0) : T.passes H f := by
  have he := Fintype.card_eq_zero_iff.mp h
  have hs : s = 0 := by
    have hle := card_le_univ (f.colors x)
    rw [f.size,h] at hle
    omega
  refine ⟨⟨fun _ => ∅,fun _ => hs.symm,fun _ _ _ => by simp⟩,fun o => isEmptyElim o,?_⟩
  simp

variable [DecidableEq Ω]

private lemma block {S : Finset Ω} (h : f.Part S t) (hp : T.passes H h.toFold) :
    ∃ g : Fold H Ω t, (∀ w, g.colors w ⊆ S) ∧
      (∀ o ∈ S, T.localRel (f.supportAt o) (g.supportAt o)) ∧
      (∑ o ∈ S, T.score (f.supportAt o) (g.supportAt o)) ∈ T.accept := by
  obtain ⟨g,hl,hs⟩ := hp
  let e := Function.Embedding.subtype (· ∈ S)
  let y : Fold H Ω t := ⟨fun v => (g.colors v).map e,fun v => (card_map ..).trans (g.size v),
    fun _ _ h => (disjoint_map _).mpr (g.separate h)⟩
  have he (o : S) : y.supportAt o.val = g.supportAt o := by
    ext v
    exact mem_map' e
  refine ⟨y,?_,?_,?_⟩
  · intro v o ho
    obtain ⟨i,-,rfl⟩ := mem_map.mp ho
    exact i.property
  · intro o ho
    let i : S := ⟨o,ho⟩
    exact (h.supportAt i ▸ he i ▸ hl i)
  · rw [sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
    simpa only [h.supportAt,he] using hs

private lemma union {A B : Finset Ω} (h : Disjoint A B)
    (ha : f.Part A t) (hb : f.Part B u)
    (pa : T.passes H ha.toFold) (pb : T.passes H hb.toFold) :
    ∃ g : Fold H Ω (t+u), (∀ o ∈ A ∪ B, T.localRel (f.supportAt o) (g.supportAt o)) ∧
      (∑ o ∈ A ∪ B, T.score (f.supportAt o) (g.supportAt o)) ∈ T.accept := by
  obtain ⟨a,sa,la,qa⟩ := block ha pa
  obtain ⟨b,sb,lb,qb⟩ := block hb pb
  let g : Fold H Ω (t+u) :=
    ⟨fun v => a.colors v ∪ b.colors v,
     fun v => by rw [card_union_of_disjoint (h.mono (sa v) (sb v)),a.size,b.size],
     fun v w e => disjoint_union_left.mpr
       ⟨disjoint_union_right.mpr ⟨a.separate e,h.mono (sa v) (sb w)⟩,
        disjoint_union_right.mpr ⟨h.symm.mono (sb v) (sa w),b.separate e⟩⟩⟩
  have hA (o) (ho : o ∈ A) : g.supportAt o = a.supportAt o := by
    ext v
    have hn : o ∉ b.colors v := fun h' => disjoint_left.mp h ho (sb v h')
    simp [Fold.supportAt,g,hn]
  have hB (o) (ho : o ∈ B) : g.supportAt o = b.supportAt o := by
    ext v
    have hn : o ∉ a.colors v := fun h' => disjoint_left.mp h (sa v h') ho
    simp [Fold.supportAt,g,hn]
  refine ⟨g,?_,?_⟩
  · intro o ho
    rcases mem_union.mp ho with ho | ho
    · rw [hA o ho]; exact la o ho
    · rw [hB o ho]; exact lb o ho
  · rw [sum_union h]
    apply T.accept.add_mem
    · convert qa using 1
      exact sum_congr rfl fun o ho => by rw [hA o ho]
    · convert qb using 1
      exact sum_congr rfl fun o ho => by rw [hB o ho]

theorem glue [Fintype Ω] {A : Finset Ω} (ha : f.Part A t)
    (hb : f.Part (univ \ A) (s-t)) (x : V)
    (pa : T.passes H ha.toFold) (pb : T.passes H hb.toFold) :
    T.passes H f := by
  have ht := f.whole.mono ha (subset_univ A) x
  have he : A ∪ (univ \ A) = univ := by ext; simp
  have hg := union sdiff_disjoint.symm ha hb pa pb
  rw [he,Nat.add_sub_of_le ht] at hg
  obtain ⟨g,hl,hq⟩ := hg
  exact ⟨g,fun o => hl o (mem_univ _),hq⟩

end PaletteTest
end FracDenom
