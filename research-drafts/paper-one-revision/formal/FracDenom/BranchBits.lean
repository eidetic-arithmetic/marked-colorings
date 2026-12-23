/-
One triangle for the three sectors and one per bit, sharing the
third sector. Read every bit at every position in the first sector.
-/
import FracDenom.BranchPath

open Finset SimpleGraph
namespace FracDenom.Branch

variable {W Ω : Type} {s : ℕ}

abbrev Bank (W : Type) := Option (Option W × Bool)

def first (W : Type) : Bank W := some (none,true)
def second (W : Type) : Bank W := some (none,false)
def flag (w : W) (b : Bool) : Bank W := some (some w,b)

def touch : Bank W → Bank W → Prop
  | none,none => False
  | none,some _ => True
  | some _,none => True
  | some (i,b),some (j,c) => i = j ∧ b ≠ c

def bank (W : Type) : SimpleGraph (Bank W) where
  Adj := touch
  symm := ⟨by
    rintro (_|⟨a,b⟩) (_|⟨d,e⟩) <;> simp [touch]; grind⟩
  loopless := ⟨by rintro (_|⟨a,b⟩) <;> simp [touch]⟩

theorem bank_size [Fintype W] : Fintype.card (Bank W) = 2*Fintype.card W+3 := by
  simp only [Bank,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
  omega

theorem linked (W : Type) : (bank W).Connected := by
  have h (x : Bank W) : (bank W).Reachable x none := by
    cases x with
    | none => exact .rfl
    | some x => exact Adj.reachable (show (bank W).Adj (some x) none from trivial)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem absent (w : W) (b : Bool) : ¬ (bank W).Adj (first W) (flag w b) := fun h => nomatch h.1

def Sample (f : Fold (bank W) Ω s) (σ : Fin s → W → Bool) :=
  ∃ e : Fin s ↪ Ω, univ.map e = f.colors (first W) ∧
    ∀ i w b, e i ∈ f.colors (flag w b) ↔ σ i w = b

variable [Fintype Ω] [DecidableEq Ω] {f : Fold (bank W) Ω s} {σ : Fin s → W → Bool}

theorem sectors (hn : Fintype.card Ω = 3*s) (f : Fold (bank W) Ω s) (j : Option W) :
    Sectors s (f.colors (some (j,true))) (f.colors (some (j,false))) (f.colors none) :=
  partition hn (f.size _) (f.size _) (f.size _) (f.separate ⟨rfl,by decide⟩)
    (f.separate trivial) (f.separate trivial)

theorem sample (hn : Fintype.card Ω = 3*s) (f : Fold (bank W) Ω s) :
    ∃ σ, Sample f σ := by
  let a : Fin s ≃ ↥(f.colors (first W)) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (f.size _))).symm
  let e := a.toEmbedding.trans (Function.Embedding.subtype _)
  have hi (i) : e i ∈ f.colors (first W) := (a i).property
  refine ⟨fun i w => decide (e i ∈ f.colors (flag w true)),e,?_,?_⟩
  · exact eq_of_subset_of_card_le (by
      intro x h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact hi i) (by simp [f.size])
  · intro i w b
    have h := sectors hn f (some w)
    cases b
    · simp only [decide_eq_false_iff_not]
      refine ⟨fun hw => Finset.disjoint_left.mp h.pq.symm hw,fun hw => ?_⟩
      exact ((h.all (e i)).resolve_left hw).resolve_right
        (Finset.disjoint_left.mp (sectors hn f none).pr (hi i))
    · simp

omit [Fintype Ω] in
theorem Sample.count (h : Sample f σ) (w : W) :
    f.joint (first W) (flag w true) = (univ.filter fun i => σ i w = true).card := by
  obtain ⟨e,he,hb⟩ := h
  have hx : f.colors (first W) ∩ f.colors (flag w true) =
      (univ.filter fun i => σ i w = true).map e := by
    rw [← he]
    ext x
    constructor
    · intro hm
      obtain ⟨ha,hc⟩ := mem_inter.mp hm
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,(hb ..).mp hc⟩,rfl⟩
    · intro hm
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hm
      exact mem_inter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(hb ..).mpr (mem_filter.mp hi).2⟩
  rw [Fold.joint,hx,card_map]

def bit (σ : Fin s → W → Bool) (i : Fin s) : Option W → Bool
  | none => true
  | some w => σ i w

def stripe (σ : Fin s → W → Bool) (i : Fin s) : Bank W → Fin 3
  | none => 2
  | some (w,b) => if bit σ i w = b then 0 else 1

theorem different (σ : Fin s → W → Bool) (i : Fin s) {x y : Bank W} (h : (bank W).Adj x y) :
    stripe σ i x ≠ stripe σ i y := by
  rcases x with _|⟨w,b⟩ <;> rcases y with _|⟨z,c⟩ <;> simp [bank,touch,stripe] at * <;> grind [cases Bool]

def line (σ : Fin s → W → Bool) (v : Bank W) : Fin s ↪ (Fin s × Fin 3) :=
  ⟨fun i => (i,stripe σ i v),fun _ _ h => congrArg Prod.fst h⟩

theorem encode (σ : Fin s → W → Bool) :
    ∃ f : Fold (bank W) (Fin s × Fin 3) s, Sample f σ := by
  refine ⟨⟨fun v => univ.map (line σ v),fun _ => by simp,?_⟩,line σ (first W),rfl,?_⟩
  · intro x y h
    apply Finset.disjoint_left.mpr
    rintro _ hi hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hi
    obtain ⟨j,_,he⟩ := mem_map.mp hj
    have eh : j = i := congrArg Prod.fst he
    subst j
    exact different σ i h (congrArg Prod.snd he.symm)
  · intro i w b
    change line σ (first W) i ∈ univ.map (line σ (flag w b)) ↔ σ i w = b
    simp [mem_map,line,stripe,flag,first,bit]
    by_cases h : σ i w = b <;> simp [h]

end FracDenom.Branch
