/-
For two marked sets at fixed fold and palette size, their intersection
size classifies the orbits of permutations of the palette.
-/
import FracDenom.IntegralTest
import FracDenom.VetoRange

open Finset SimpleGraph

namespace FracDenom
variable {V Ω Ω' I : Type} {G : SimpleGraph V} {s n m : ℕ}

/-- Assign exactly the given sets at the two vertices. -/
def PairSets (G : SimpleGraph V) (a b : V) (s : ℕ) (A B : Finset Ω) : Prop :=
  ∃ f : Fold G Ω s, f.colors a = A ∧ f.colors b = B

def pairCount (G : SimpleGraph V) (a b : V) (s n z : ℕ) : Prop :=
  Occurs G a (Direct.single b) s n (fun _ => z)

theorem Occurs.pad {a : V} {b : I → V} {z : I → ℕ} (h : Occurs G a b s n z)
    (hn : n ≤ m) : Occurs G a b s m z := by
  obtain ⟨Ω,i,j,f,rfl,hf⟩ := h
  let g : Fold G (Fin (m-Fintype.card Ω)) 0 := ⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩
  refine ⟨_,inferInstance,inferInstance,f.sum g,?_,fun k => ?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le hn]
  · change (f.sum g).joint a (b k) = z k
    rw [Fold.sum_joint,hf]
    simp [g,Fold.joint]

namespace PairSets
variable [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']
    {A B : Finset Ω} {C D : Finset Ω'}

def flag (A B : Finset Ω) (o : Ω) := (decide (o ∈ A),decide (o ∈ B))

private lemma sizes (ha : A.card = s) (hb : B.card = s) (u : Bool × Bool) :
    Fintype.card {o // flag A B o = u} =
      match u with
      | (true,true) => (A ∩ B).card
      | (false,false) => Fintype.card Ω - (2*s - (A ∩ B).card)
      | _ => s - (A ∩ B).card := by
  rw [Fintype.card_subtype]
  rcases u with ⟨_ | _,_ | _⟩
  · have e : univ.filter (fun o => flag A B o = (false,false)) = univ \ (A ∪ B) := by
      ext; simp [flag]
    rw [e,card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_union_add_card_inter A B
    simp only
    omega
  · have e : univ.filter (fun o => flag A B o = (false,true)) = B \ (A ∩ B) := by
      ext; simp [flag]; tauto
    rw [e,card_sdiff_of_subset inter_subset_right,hb]
  · have e : univ.filter (fun o => flag A B o = (true,false)) = A \ (A ∩ B) := by
      ext; simp [flag]
    rw [e,card_sdiff_of_subset inter_subset_left,ha]
  · have e : univ.filter (fun o => flag A B o = (true,true)) = A ∩ B := by
      ext; simp [flag]
    rw [e]

theorem transport (hn : Fintype.card Ω = Fintype.card Ω')
    (ha : A.card = s) (hb : B.card = s) (hc : C.card = s) (hd : D.card = s)
    (hz : (A ∩ B).card = (C ∩ D).card) :
    ∃ e : Ω ≃ Ω', A.map e.toEmbedding = C ∧ B.map e.toEmbedding = D := by
  let r := fun u => Fintype.equivOfCardEq (show Fintype.card {o // flag A B o = u} =
      Fintype.card {o // flag C D o = u} by rw [sizes ha hb,sizes hc hd,hn,hz])
  let e := Equiv.ofFiberEquiv r
  have hf (o : Ω) : flag C D (e o) = flag A B o := Equiv.ofFiberEquiv_map r o
  refine ⟨e,?_,?_⟩
  · ext p
    obtain ⟨o,rfl⟩ := e.surjective p
    exact (mem_map' e.toEmbedding).trans (by simpa [flag] using congrArg Prod.fst (hf o).symm)
  · ext p
    obtain ⟨o,rfl⟩ := e.surjective p
    exact (mem_map' e.toEmbedding).trans (by simpa [flag] using congrArg Prod.snd (hf o).symm)

omit [Fintype Ω'] [DecidableEq Ω'] in
theorem iff {a b : V} (ha : A.card = s) (hb : B.card = s) :
    PairSets G a b s A B ↔ pairCount G a b s (Fintype.card Ω) (A ∩ B).card := by
  constructor
  · rintro ⟨f,rfl,rfl⟩
    exact ⟨Ω,_,_,f,rfl,fun _ => rfl⟩
  · rintro ⟨U,j,k,f,hF,hf⟩
    obtain ⟨e,h1,h2⟩ := transport hF (f.size a) (f.size b) ha hb (hf ())
    exact ⟨f.relabel e,h1,h2⟩

end PairSets
end FracDenom
