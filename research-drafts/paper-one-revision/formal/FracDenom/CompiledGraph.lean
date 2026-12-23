/-
Composing an arbitrary finite list of multiplications with a count
program. The degree-four realization also admits all roundings and
an independent budget of complete freedom.
-/
import FracDenom.Multiplier
import FracDenom.Tolerance

open Finset SimpleGraph
namespace FracDenom.Direct
open Base3 Sectors
variable {V I J W C E : Type} {P : ℕ → (I → ℕ) → Prop} {B : ℝ} {s t L : ℕ}

theorem Compiles.bounded (h : Compiles P B) (hs : 0 < s) {x : I → ℕ}
    (hx : P s x) (i : I) : x i ≤ s := by
  obtain ⟨_,_,_,_,_,_,_,_,-,-,ht⟩ := h
  exact ((ht s hs x).mpr hx).bounded i

theorem Compiles.products (h : Compiles P B) (S : Finset J) (q : J → ℕ) (a b : J → I) :
    Compiles (fun s x => P s x ∧ ∀ j ∈ S, x (b j) = q j*x (a j))
      (B + 372000 * ∑ j ∈ S, forcingSize (q j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    let v : Bool → I := fun flag => if flag then b i else a i
    refine (ih.attach (ProductRow.compile (q i)) v).weaken ?_ ?_
    · rw [sum_insert hi]; linarith
    intro s hs x
    rw [forall_mem_insert]
    exact ⟨fun ⟨⟨hx,he⟩,h'⟩ => ⟨hx,h'.2.2,he⟩,
      fun ⟨hx,he,h'⟩ => ⟨⟨hx,h'⟩,h.bounded hs hx _,h.bounded hs hx _,he⟩⟩

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : V} {b : I → V}

structure CountGraph (P : ℕ → (I → ℕ) → Prop) (L : ℕ)
    (G : SimpleGraph V) (a : V) (b : I → V) : Prop where
  chi : fracChromaticNumber G = 3
  degree : DegLE G 4
  left : (G.neighborSet a).ncard = 2
  right : ∀ i, (G.neighborSet (b i)).ncard = 2
  joined : ∀ i, DegLE (G ⊔ edge a (b i)) 4
  rounds : Rounds G a b
  box : OpenBox G a b L
  exact : ∀ s, 0 < s → ∀ x, Occurs G a b s (3*s) x ↔ P s x

theorem Horizon.reads {Y : Sys W C E} {b : W → V} (h : Horizon Y L G a b)
    (v : I → W) (hs : 0 < s) (x : I → ℕ) :
    Occurs G a (b ∘ v) s (3*s) x ↔ Reads Y v s x := by
  constructor
  · rintro ⟨Ω,i,j,f,hn,hf⟩
    obtain ⟨σ,hσ,he⟩ := (h.tight s hs (fun w => f.joint a (b w))).mp
      ⟨Ω,i,j,f,hn,fun _ => rfl⟩
    exact ⟨σ,hσ,fun i => (he _).trans (hf i)⟩
  · rintro ⟨σ,hσ,he⟩
    have ht := (h.tight s hs _).mpr ⟨σ,hσ,fun _ => rfl⟩
    have h' : freq σ ∘ v = x := funext he
    exact h' ▸ ht.restrict v

theorem Compiles.realize (h : Compiles P B) (ht : 0 < t) {x : I → ℕ} (hx : P t x)
    (L : ℕ) (hl : 1 ≤ L) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (u : U) (v : I → U),
      CountGraph P L H u v ∧
      (Fintype.card U : ℝ) ≤ 9506000 * (B+1) + 57024000 * forcingSize L := by
  classical
  obtain ⟨W,C,E,i,j,k,Y,w,hw,hb,he⟩ := h
  obtain ⟨σ,hσ,-⟩ := (he _ ht _).mpr hx
  have hne : Image Y (mass (fun _ : Fin t => 1 / (t : ℝ)) σ) :=
    ⟨Fin t,inferInstance,_,σ,batch_uniform hσ ht,fun _ => rfl⟩
  obtain ⟨U,e,d,H,u,v,hG,hN⟩ := tolerate Y hne L
  have g := hG.exact
  exact ⟨U,e,d,H,u,v ∘ w,
    ⟨g.chi,g.degree,g.left,fun i => g.right (w i),fun i => g.joined (w i),
      (hG.rounds hl).restrict hw,g.box.restrict hw,fun s hs x =>
        (g.reads w hs x).trans (he s hs x)⟩,by linarith⟩

theorem CountGraph.prices (h : CountGraph P L G a b) (hs : 0 < s)
    [Decidable (∃ x, P s x)] :
    LeastFold G s (if ∃ x, P s x then 3*s else 3*s+1) :=
  h.rounds.folds h.chi s (exists_congr (h.exact s hs))

end FracDenom.Direct
