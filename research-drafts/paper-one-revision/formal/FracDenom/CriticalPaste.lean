/-
Only one piece may restrict the overlap at a given fold.
All remaining pieces can match that piece's actual lists.
-/
import FracDenom.CriticalPlace

open SimpleGraph Finset
namespace FracDenom.Critical
open Swing
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V} {u v : W} {f l : ℕ → ℕ} {E T : Finset ℕ}

structure Tests (G : SimpleGraph V) (x y : V) (f l : ℕ → ℕ) (E : Finset ℕ) : Prop where
  floor : ∀ s n z, pairCount G x y s n z → l s ≤ n
  fits : ∀ s, ∃ z, pairCount G x y s (f s) z
  free : ∀ s ∉ E, ∀ z ≤ s, pairCount G x y s (f s) z
  fails : ∀ s ∈ E, ¬pairCount G x y s (f s) 0
  extra : ∀ s, pairCount G x y s (f s+1) 0

theorem Tests.paste (h : Tests G x y f l E) (k : Tests H u v f (fun _ => 0) T)
    (ha : x ≠ y) (hb : u ≠ v) (hd : Disjoint E T) :
    Tests (Paste.graph G H (marks_inj ha) (marks u v)) (Paste.left V (marks u v) x)
      (Paste.left V (marks u v) y) f l (E ∪ T) := by
  have hh (s n z) :
      pairCount (Paste.graph G H (marks_inj ha) (marks u v)) (Paste.left V (marks u v) x)
        (Paste.left V (marks u v) y) s n z ↔ pairCount G x y s n z ∧ pairCount H u v s n z :=
    paste_pair (marks_inj ha) (marks_inj hb)
  refine ⟨fun s n z hz => h.floor s n z ((hh ..).mp hz).1,?_,?_,?_,
    fun s => (hh ..).mpr ⟨h.extra s,k.extra s⟩⟩
  · intro s
    by_cases hs : s ∈ E
    · obtain ⟨z,hz⟩ := h.fits s
      exact ⟨z,(hh ..).mpr ⟨hz,k.free s (disjoint_left.mp hd hs) z (hz.bounded ())⟩⟩
    obtain ⟨z,hz⟩ := k.fits s
    exact ⟨z,(hh ..).mpr ⟨h.free s hs z (hz.bounded ()),hz⟩⟩
  · intro s hs z hz
    simp only [mem_union,not_or] at hs
    exact (hh ..).mpr ⟨h.free s hs.1 z hz,k.free s hs.2 z hz⟩
  intro s hs h0
  obtain ⟨hu,hv⟩ := (hh ..).mp h0
  exact (mem_union.mp hs).elim (fun e => h.fails s e hu) (fun e => k.fails s e hv)

def Builds (f l : ℕ → ℕ) (E : Finset ℕ) :=
  ∃ D A B : ℕ, ∀ g : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
    Place G x y g D ∧ Fintype.card V ≤ A*B^g ∧ Tests G x y f l E

theorem Builds.paste (h : Builds f l E) (k : Builds f (fun _ => 0) T) (hd : Disjoint E T) :
    Builds f l (E ∪ T) := by
  classical
  obtain ⟨D,A,B,h⟩ := h
  obtain ⟨d,a,b,k⟩ := k
  refine ⟨D+d,A*B+a*b,max B b,fun g => ?_⟩
  obtain ⟨V,i,G,x,y,p,hV,h⟩ := h (g+1)
  obtain ⟨W,j,H,u,v,q,hW,k⟩ := k (g+1)
  refine ⟨_,inferInstance,_,_,_,p.install q,?_,h.paste k p.distinct q.distinct hd⟩
  rw [Fintype.card_sum,add_mul]
  refine Nat.add_le_add (hV.trans ?_) ((Fintype.card_subtype_le _).trans (hW.trans ?_))
  · rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left ..) _)
  rw [pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right ..) _)

end FracDenom.Critical
