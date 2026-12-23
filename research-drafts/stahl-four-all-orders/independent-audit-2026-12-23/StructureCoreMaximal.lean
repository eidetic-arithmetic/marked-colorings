import StructureCore

namespace StahlStructure
open StahlFour

/-- Exhaustively enumerate the masks by adjoining the value at the first
    coordinate. Completeness is proved; uniqueness is unnecessary for
    the greedy maximal extension. -/
def masks : (n : Nat) → List (Mask n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (masks n).flatMap fun t =>
      [Fin.cases false t, Fin.cases true t]

theorem masks_complete (n : Nat) (s : Mask n) : s ∈ masks n := by
  induction n with
  | zero =>
    have he : s = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    simp [masks,he]
  | succ n ih =>
    let tail : Mask n := fun i => s i.succ
    have hm := ih tail
    have he : s = Fin.cases (s 0) tail := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [tail]
    simp only [masks,List.mem_flatMap]
    refine ⟨tail,hm,?_⟩
    rw [he]
    cases h : s 0 <;> simp

def maybeFour (s : Mask n) : Option (FourSet n) :=
  if h : (List.finRange n).countP s = 4 then some ⟨s,h⟩ else none

def allFour (n : Nat) : List (FourSet n) := (masks n).filterMap maybeFour

theorem allFour_complete (s : FourSet n) : s ∈ allFour n := by
  simp only [allFour,List.mem_filterMap]
  refine ⟨s.val,masks_complete _ _,?_⟩
  simp [maybeFour,s.property]
  cases s; rfl

def Subfamily (f g : Family n) : Prop :=
  ∀ s, f s = true → g s = true

theorem subfamily_refl (f : Family n) : Subfamily f f := fun _ h => h

theorem subfamily_trans {f g h : Family n} (fg : Subfamily f g)
    (gh : Subfamily g h) : Subfamily f h := fun s hs => gh s (fg s hs)

theorem meets_sym {s t : FourSet n} (h : Meets s t) : Meets t s := by
  obtain ⟨i,hi,hj⟩ := h
  exact ⟨i,hj,hi⟩

def CanAdd (f : Family n) (s : FourSet n) : Prop :=
  ∀ t, f t = true → Meets s t

noncomputable def addOne (f : Family n) (s : FourSet n) : Family n := by
  classical
  exact if CanAdd f s then fun t => f t || decide (t = s) else f

theorem addOne_subfamily (f : Family n) (s : FourSet n) :
    Subfamily f (addOne f s) := by
  classical
  intro t ht
  unfold addOne
  split <;> simp [ht]

theorem addOne_keeps_intersecting (f : Family n) (s : FourSet n)
    (hf : Intersecting f) : Intersecting (addOne f s) := by
  classical
  unfold addOne
  split
  · rename_i hcan
    intro t u ht hu
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ht hu
    rcases ht with ht | ht <;> rcases hu with hu | hu
    · exact hf t u ht hu
    · subst u; exact meets_sym (hcan t ht)
    · subst t; exact hcan u hu
    · subst t; subst u
      obtain ⟨i,hi⟩ := four_nonempty s
      exact ⟨i,hi,hi⟩
  · exact hf

theorem addOne_can (f : Family n) (s : FourSet n) (h : CanAdd f s) :
    addOne f s s = true := by
  classical
  simp [addOne,h]

noncomputable def extendOn (f : Family n) : List (FourSet n) → Family n
  | [] => f
  | s :: ss => extendOn (addOne f s) ss

theorem extendOn_subfamily (f : Family n) (xs : List (FourSet n)) :
    Subfamily f (extendOn f xs) := by
  induction xs generalizing f with
  | nil => exact subfamily_refl f
  | cons s ss ih =>
    exact subfamily_trans (addOne_subfamily f s) (ih (addOne f s))

theorem extendOn_intersecting (f : Family n) (xs : List (FourSet n)) (hf : Intersecting f) :
    Intersecting (extendOn f xs) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons s ss ih => exact ih (addOne f s) (addOne_keeps_intersecting f s hf)

theorem extendOn_addable (f : Family n) (xs : List (FourSet n))
    (s : FourSet n) (hs : s ∈ xs) (hc : CanAdd (extendOn f xs) s) :
    extendOn f xs s = true := by
  induction xs generalizing f with
  | nil => simp at hs
  | cons t ts ih =>
    rcases List.mem_cons.mp hs with he | hm
    · subst t
      have hcan : CanAdd f s := fun v hv => hc v (extendOn_subfamily f (s::ts) v hv)
      exact extendOn_subfamily (addOne f s) ts s (addOne_can f s hcan)
    · exact ih (addOne f t) hm hc

/-- Greedy enlargement over the actual exhaustive list produces a
    maximal intersecting superfamily of every intersecting family. -/
theorem maximal_extension (f : Family n) (hf : Intersecting f) :
    ∃ g, Subfamily f g ∧ MaximalIntersecting g := by
  let g := extendOn f (allFour n)
  exact ⟨g,extendOn_subfamily f _, extendOn_intersecting f _ hf,
    fun s hs => extendOn_addable f _ s (allFour_complete s) hs⟩

theorem nonstar_preserved (f g : Family n) (hfg : Subfamily f g)
    (hn : ¬ ∃ i, IsStar f i) : ¬ ∃ i, IsStar g i := by
  intro h
  obtain ⟨i,hi⟩ := h
  exact hn ⟨i,fun s hs => hi s (hfg s hs)⟩

inductive Aligned : List (Family n) → List (Family n) → Prop where
  | nil : Aligned [] []
  | cons {f g fs gs} : Subfamily f g → Aligned fs gs → Aligned (f::fs) (g::gs)

theorem incidence_mono (fs gs : List (Family n)) (s : FourSet n)
    (h : Aligned fs gs) : incidence fs s ≤ incidence gs s := by
  induction h with
  | nil => simp [incidence]
  | @cons f g fs gs hfg htail ih =>
    simp only [incidence,List.countP_cons] at *
    have ht : f s = true → g s = true := hfg s
    cases hf : f s <;> cases hg : g s <;> simp_all <;> omega

/-- Enlarge every palette class, preserving the palette length, every
    marked demand, and the nonstar property if it held initially. -/
theorem maximal_cover (fs : List (Family n)) (base : Nat) (e : Fin n → Nat)
    (hc : Covers fs base e) :
    ∃ gs : List (Family n), gs.length = fs.length ∧
      Covers gs base e ∧
      (∀ g ∈ gs, MaximalIntersecting g) ∧
      Aligned fs gs := by
  have hex : ∃ gs : List (Family n), gs.length = fs.length ∧
      (∀ g ∈ gs, MaximalIntersecting g) ∧ Aligned fs gs := by
    have hi := hc.1
    clear hc
    induction fs with
    | nil => exact ⟨[],rfl,by simp,Aligned.nil⟩
    | cons f fs ih =>
      obtain ⟨g,hfg,hg⟩ := maximal_extension f (hi f (by simp))
      obtain ⟨gs,hl,hm,hh⟩ := ih (fun v hv => hi v (by simp [hv]))
      refine ⟨g::gs,by simp [hl],?_,Aligned.cons hfg hh⟩
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · subst v; exact hg
      · exact hm v h
  obtain ⟨gs,hl,hm,hr⟩ := hex
  refine ⟨gs,hl,?_,hm,hr⟩
  exact ⟨fun g hg => (hm g hg).1,fun s => Nat.le_trans (hc.2 s) (incidence_mono _ _ _ hr)⟩

#print axioms masks_complete
#print axioms allFour_complete
#print axioms maximal_extension
#print axioms nonstar_preserved
#print axioms maximal_cover
end StahlStructure

