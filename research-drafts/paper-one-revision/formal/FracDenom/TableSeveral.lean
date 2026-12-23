/-
At each fold only one of the attached graphs need be read.
All the others accept the same assignment with its exact names.
-/
import FracDenom.TableOrbit

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Paste

abbrev Record (f : ℕ → ℕ) (I : Type) := ∀ s, (I → Palette (f s) s) → Prop

structure Report {I V : Type} (G : SimpleGraph V) (a : I → V)
    (f : ℕ → ℕ) (E : Finset ℕ) (R : Record f I) : Prop where
  floor : Floor G f
  budget : ∀ s X, Supports G a X ↔ (s ∈ E → R s X)
  extra : ∀ ⦃s n⦄, f s < n → ∀ X : I → Palette n s, Supports G a X

def Provides {I : Type} (f : ℕ → ℕ) (E : Finset ℕ) (R : Record f I) :=
  ∃ d A B : ℕ, ∀ g : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ A*B^g ∧ Report G a f E R

variable {I V W : Type} {G : SimpleGraph V} {a : I → V}
    {H : SimpleGraph W} {b : I → W} {t : ℕ} {f : ℕ → ℕ} {E : Finset ℕ} {R : Record f I}

theorem Report.insert (h : Report G a f E R) (k : Test H b f t (R t))
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Report (graph G H ha b) (left V b ∘ a) f (insert t E) R := by
  have he {s n} (X : I → Palette n s) : Supports (graph G H ha b) (left V b ∘ a) X ↔
      Supports G a X ∧ Supports H b X := attached (σ := id) (a := a) ha hb X
  refine ⟨h.floor.attach H ha b,?_,fun _ _ hs X => (he _).mpr
    ⟨h.extra hs X,k.other hs.le (Or.inr hs) X⟩⟩
  intro s X
  rw [he,h.budget,mem_insert]
  rcases eq_or_ne s t with rfl|hn
  · rw [k.atPrice]; tauto
  rw [and_iff_left (k.other le_rfl (Or.inl hn) X)]
  simp [hn]

theorem Provides.insert [Nonempty I] (h : Provides f E R) (k : Viable f t (R t)) :
    Provides f (insert t E) R := by
  classical
  obtain ⟨d,a,b,h⟩ := h
  obtain ⟨e,A,B,k⟩ := k
  refine ⟨d+e,a+1*(A*B),max b B,fun g => ?_⟩
  obtain ⟨V,i,G,u,hg,hV,p⟩ := h g
  obtain ⟨W,j,H,v,hh,hW,_,q⟩ := k (g+1)
  have hl : Fintype.card (Vertex V v) ≤ a*b^g+1*(A*B^(g+1)) := by
    rw [one_mul]
    exact Paste.order.trans (Nat.add_le_add hV hW)
  exact ⟨_,inferInstance,_,_,hg.attach hh Function.injective_id,hl.trans (merge_size ..),
    p.insert q hg.inject hh.inject⟩

variable [Fintype I]

theorem many_sites [Nonempty I] (h : Basis f)
    (ht : ∀ t ∈ E, Rich f t) (hr : ∀ t ∈ E, Invariant (R t)) : Provides f E R := by
  induction E using Finset.induction with
  | empty =>
    obtain ⟨d,A,B,u⟩ := h.seed I
    refine ⟨d,A,B,fun g => ?_⟩
    obtain ⟨V,i,G,a,hg,hv,hf,j⟩ := u g
    exact ⟨V,i,G,a,hg,hv,hf,fun s X => ⟨by simp,fun _ => j s _ le_rfl X⟩,
      fun s n hs => j s n hs.le⟩
  | insert t T _ ih =>
    exact (ih (fun _ e => ht _ (mem_insert_of_mem e)) (fun _ e => hr _ (mem_insert_of_mem e))).insert
      ((ht t (mem_insert_self ..)).any _ (hr t (mem_insert_self ..)))

end FracDenom.Interpolation
