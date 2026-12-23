/-
One fixed graph, one drawing, one matching, and all settings.
The visible terminals retain both formulations of tight counts.
-/
import FracDenom.DiagramAction
import FracDenom.DiagramSwitches

open SimpleGraph
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 800000
namespace FracDenom.Diagram
open Board PlanarEmbed

variable {J R V : Type} [Fintype V] [DecidableEq V] {m L : ℕ} {M : Family J m}
    {G : SimpleGraph V} {a : V} {b : Fin m → V} {S : AddSubmonoid (Data m)}

structure Result (S : AddSubmonoid (Data m)) (L : ℕ)
    (G : SimpleGraph V) (a : V) (b : Fin m → V) : Prop extends Profile S L G a b where
  triangle : ∃ v, TriangleAt G v
  left : NoSlack G 3 a
  right : ∀ i, NoSlack G 3 (b i)

theorem Result.multisets (h : Result S L G a b) (s : ℕ) (z : Fin m → ℕ) :
    (∃ l : IntColoring G 3 s, ∀ i, intEvent l.w {a} {b i} = z i) ↔ (s,z) ∈ S := by
  rw [← h.exact]
  exact ⟨fun ⟨l,hl⟩ => Occurs.of_noSlack h.left h.right l hl,Occurs.toInt⟩

theorem Profile.planar (h : Profile S L G a b) (N : Board.Numbering V) :
    Result S L (N.tracks.network G) (N.tracks.tip a) (N.tracks.tip ∘ b) := by
  refine ⟨⟨?_,fun s z => (N.tracks.tight (N.covers G)).trans (h.exact s z),
    fun s d hs hd z hz he => N.tracks.occurs (Nat.le_add_right ..) (h.spare s d hs hd z hz he)⟩,
    ⟨_,N.tracks.triangular G a⟩,N.tracks.no_slack _ _,fun _ => N.tracks.no_slack _ _⟩
  rintro x ⟨f,hf,hx⟩
  obtain ⟨g,hg,_,he⟩ := N.tracks.from_array (N.covers G) f hf
  exact h.real ⟨g,hg,fun i => (fullLaw_pair he a (b i)).symm.trans (hx i)⟩

variable [Fintype J]

structure Realizes (M : Family J m) (L : ℕ) (G : SimpleGraph V) (e : J → V × V)
    (a : V) (b : Fin m → V) (p : V → Board.Point) : Prop where
  switches : Optional G e
  plane : IsStraightLineEmbedding (select G e Finset.univ) p
  degree : DegLE (select G e Finset.univ) 4
  apart : ∀ i, b i ≠ a
  distinct : Function.Injective b
  test : ∀ i, ¬ (select G e Finset.univ).Adj a (b i) ∧
    IsStraightLineEmbedding (select G e Finset.univ ⊔ edge a (b i)) p ∧
    DegLE (select G e Finset.univ ⊔ edge a (b i)) 4
  setting : ∀ T, Result (M T) L (select G e T) a b

def Attainable (M : Family J m) (L : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U)
    (e : J → U × U) (x : U) (y : Fin m → U) (p : U → Board.Point), Realizes M L H e x y p

variable [Fintype R] [DecidableEq J] {A : ListOf M R} {c : Index J R m → V}

theorem Core.planar (h : Core (A.Feasible L) G a c) (hm : Regular M) (hl : 0 < L) :
    Attainable M L := by
  obtain ⟨N,hn⟩ := Numbering.exists_first a
  subst a
  let B := G ⊔ edge N.first (c (ctrl none))
  let f (j : J) := c (ctrl (some j))
  have hi : Function.Injective f := fun _ _ he => Option.some.inj (Sum.inl.inj (h.distinct he))
  have hf (j) : f j ≠ N.first := (h.apart _).symm
  have ha (j) : ¬ B.Adj (f j) N.first := by
    rintro (e|e)
    · exact h.absent (some j) e.symm
    rcases ((edge_adj ..).mp e).1 with ⟨e,_⟩|⟨e,_⟩
    · exact hf j e
    · have he := h.distinct e; simp [ctrl] at he
  let H := N.tracks.network B
  let e := N.pair f
  have he (T : Finset J) :
      N.tracks.network (active G N.first (c ∘ ctrl) T) = select H e T :=
    N.physical B hf T
  have hout : Function.Injective (fun i : Fin m => c (out i)) :=
    fun _ _ he => Sum.inl.inj (Sum.inr.inj (h.distinct he))
  refine ⟨_,inferInstance,inferInstance,H,e,N.tracks.tip N.first,
    N.tracks.tip ∘ (c ∘ out),N.layout.position,
    ⟨N.optional B hi ha,?_,?_,fun i => N.tracks.tip_injective.ne (h.apart _).symm,
      N.tracks.tip_injective.comp hout,?_,?_⟩⟩
  · rw [← he]; exact N.all_planar _
  · rw [← he]; exact N.tracks.degree _
  · intro i
    rw [← he]
    exact N.spoke _ (x := c (out i)) (h.apart _).symm
  · intro T
    rw [← he]; exact (h.profile hm hl T).planar N

omit [DecidableEq J] in
theorem Regular.realize (hm : Regular M) (hl : 0 < L) : Attainable M L := by
  classical
  obtain ⟨W,i,j,⟨A⟩⟩ := hm.list
  obtain ⟨n,hn,-⟩ := A.controls L
  have eq : Condition (A.rows L) = A.Feasible L :=
    funext fun s => funext fun x => propext (A.rows_iff s x L)
  have hne : ∃ x, Condition (A.rows L) 1 x := ⟨_,by rw [eq]; exact hn⟩
  obtain ⟨U,j,k,H,x,y,h⟩ := core _ hne
  rw [eq] at h
  exact h.planar hm hl

end FracDenom.Diagram
