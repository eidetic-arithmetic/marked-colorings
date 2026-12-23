/-
Use the given lists for one group at each triple, keeping its three other groups fixed.
-/
import FracDenom.DoublingGroups
import FracDenom.BoardSpare

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}
variable {hc : 3 ≤ c} {z : Tri c} {A : Letters c → Finset Ω}
variable {B : V → Option (Tri c) → Letters c → Finset Ω}

theorem Groups.piece {I : Type} {A : I → Finset Ω} [Fintype I] [DecidableEq I]
    (p : Groups univ k A) (S : Finset I) : Groups S k A :=
  ⟨fun x _ => p.size x (mem_univ _),fun _ _ _ _ n => p.apart (mem_univ _) (mem_univ _) n⟩

theorem Groups.new [Fintype Ω] (p : Groups univ k A) (m : 2*c*k ≤ Fintype.card Ω)
    (z : Tri c) (h : i ∉ z.val) {X : Finset Ω} (s : X.card = k)
    (w : Disjoint X (z.val.biUnion A)) :
    ∃ L, Groups univ k L ∧ L i = X ∧ ∀ j ∈ z.val, L j = A j := by
  obtain ⟨P,q,r,t⟩ := (p.piece z.val).add h s w
  obtain ⟨L,u,v⟩ := q.complete (by rw [Fintype.card_fin]; exact m)
  exact ⟨L,u,(v _ (mem_insert_self ..)).trans r,fun j a =>
    (v _ (mem_insert_of_mem a)).trans (t j a)⟩

theorem avoiding [Fintype Ω] (S : Finset Ω) {m : ℕ}
    (h : HasFold G k m) (b : S.card+m ≤ Fintype.card Ω) :
    ∃ L : Fold G Ω k, ∀ x, Disjoint (L.colors x) S := by
  obtain ⟨I,i,rfl,⟨P⟩⟩ := h
  let U := univ \ S
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card I ≤ Fintype.card U by
    rw [Fintype.card_coe,show U = univ \ S from rfl,
      card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  let r : I ↪ Ω := f.trans (Function.Embedding.subtype _)
  refine ⟨P.rename r,fun x => Finset.disjoint_left.mpr ?_⟩
  intro o ho
  obtain ⟨u,_,rfl⟩ := mem_map.mp ho
  exact (mem_sdiff.mp (f u).property).2

structure Plan (hc : 3 ≤ c) (G : SimpleGraph V) (k : ℕ) (A : Letters c → Finset Ω)
    (B : V → Option (Tri c) → Letters c → Finset Ω) : Prop where
  base : Groups univ k A
  groups : ∀ x u, Groups univ k (B x u)
  same : ∀ x, B x none = A
  agree : ∀ x z, ∀ a ∈ z.val, B x (some z) a = A a
  send : ∀ ⦃x y⦄, G.Adj x y → ∀ z, Disjoint (B x (some z) (extra hc z)) (B y (some z) (extra hc z))

theorem plan [Fintype Ω] (hc : 3 ≤ c) (m : Fintype.card Ω = 2*c*k+d)
    (h : HasFold G k ((2*c-3)*k+d)) :
    ∃ (A : Letters c → Finset Ω), ∃ B, Plan hc G k A B := by
  have s : 2*c*k ≤ Fintype.card Ω := by omega
  have init : Groups (∅ : Finset (Letters c)) k (fun _ => (∅ : Finset Ω)) :=
    ⟨by simp,by simp⟩
  obtain ⟨A,p,-⟩ := init.complete (by rw [Fintype.card_fin]; exact s)
  have w (z : Tri c) : (z.val.biUnion A).card+((2*c-3)*k+d) ≤ Fintype.card Ω := by
    rw [(p.piece _).total,z.property,Nat.sub_mul]
    have := Nat.mul_le_mul_right k (show 3 ≤ 2*c by omega)
    omega
  choose L f using fun z => avoiding _ h (w z)
  choose K g e a using fun x z => p.new s z (extra_out hc z) ((L z).size x) (f z x)
  refine ⟨A,fun x u => u.elim A (K x),p,?_,fun _ => rfl,a,?_⟩
  · rintro x (_|z)
    · exact p
    exact g x z
  intro x y u z
  change Disjoint (K x z _) (K y z _)
  rw [e x z,e y z]
  exact (L z).separate u

end FracDenom.Doubling
