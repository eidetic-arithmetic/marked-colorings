/-
A prefix of the path ends in a list avoiding a prescribed parent.
Its next step is summarized by the one new branch and that list.
-/
import FracDenom.BranchChain

open Finset SimpleGraph
namespace FracDenom.Branch.Contacts

variable {B Ω : Type} {n s : ℕ} (C : Contacts B n) (A : B → Finset Ω)

def Arm (s : ℕ) (i : Fin n) (H : Finset Ω) :=
  ∃ U L : Finset Ω, U.card = s ∧ L.card = s ∧ Disjoint U H ∧ Disjoint U (A C.p) ∧
    Disjoint U L ∧ Disjoint L (A C.q) ∧ ∀ b ∈ C.row i, Disjoint L (A b)

def Track (s : ℕ) (j : Fin (n+1)) (H : Finset Ω) :=
  ∃ f : Fin (n+1) → Finset Ω, (∀ x, (f x).card = s) ∧
    Disjoint (f 0) (A C.q) ∧ Disjoint (f 0) (A C.r) ∧ Disjoint (f j) H ∧
    ∀ i : Fin n, i.val < j.val →
      Disjoint (f i.succ) (f i.castSucc) ∧ C.Arm A s i (f i.succ)

theorem start (H : Finset Ω) :
    C.Track A s 0 H ↔ ∃ F : Finset Ω, F.card = s ∧
      Disjoint F (A C.q) ∧ Disjoint F (A C.r) ∧ Disjoint F H := by
  constructor
  · rintro ⟨f,hf,hq,hr,hh,_⟩
    exact ⟨_,hf _,hq,hr,hh⟩
  · rintro ⟨F,hf,hq,hr,hh⟩
    exact ⟨fun _ => F,fun _ => hf,hq,hr,hh,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem advance (i : Fin n) (H : Finset Ω) :
    C.Track A s i.succ H ↔ ∃ F : Finset Ω, F.card = s ∧ Disjoint F H ∧
      C.Track A s i.castSucc F ∧ C.Arm A s i F := by
  constructor
  · rintro ⟨f,hf,hq,hr,hh,hw⟩
    obtain ⟨hd,ht⟩ := hw i (Nat.lt_succ_self _)
    exact ⟨_,hf _,hh,⟨f,hf,hq,hr,hd.symm,fun j hj =>
      hw j (Nat.lt_succ_of_lt hj)⟩,ht⟩
  · rintro ⟨F,hF,hd,⟨f,hf,hq,hr,hh,hw⟩,hu⟩
    let u := Function.update f i.succ F
    have hi : i.succ.val = i.val+1 := rfl
    have e (x : Fin (n+1)) (hx : x.val ≤ i.val) : u x = f x :=
      Function.update_of_ne (by omega : x ≠ i.succ) _ _
    have t : u i.succ = F := Function.update_self ..
    refine ⟨u,?_,by rw [e 0 (Nat.zero_le _)]; exact hq,by rw [e 0 (Nat.zero_le _)]; exact hr,
      by rw [t]; exact hd,?_⟩
    · intro x
      by_cases hx : x = i.succ
      · rw [hx,t,hF]
      · rw [show u x = f x from Function.update_of_ne hx _ _,hf]
    · intro j hj
      by_cases he : j = i
      · subst j
        rw [t,e i.castSucc le_rfl]
        exact ⟨hh.symm,hu⟩
      · have h₁ : j.succ.val = j.val + 1 := rfl
        have h₂ : j.castSucc.val = j.val := rfl
        have h₃ : i.castSucc.val = i.val := rfl
        rw [e _ (by omega),e _ (by omega)]
        exact hw j (by omega)

variable [DecidableEq B]

theorem finish :
    C.tree.Accepts A s ↔ C.Track A s (Fin.last n) (A C.last) := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨fun x => u (.inl x),fun _ => h.size _,
      h.meet _ _ (show C.q ∈ C.ask (.inl 0) by simp [ask]),
      h.meet _ _ (show C.r ∈ C.ask (.inl 0) by simp [ask]),
      h.meet _ _ (show C.last ∈ C.ask (.inl (Fin.last n)) by simp [ask]),?_⟩
    intro i _
    refine ⟨h.along (show below (.inl i.succ) (.inl i.castSucc) from rfl),
      u (.inr (i,true)),u (.inr (i,false)),h.size _,h.size _,?_,?_,?_,?_,?_⟩
    · exact (h.along (show C.tree.down (.inl i.succ) (.inr (i,true)) from ⟨rfl,rfl⟩)).symm
    · exact h.meet _ _ (mem_singleton_self _)
    · exact h.along (show below (.inr (i,true)) (.inr (i,false)) from ⟨rfl,rfl,rfl⟩)
    · exact h.meet _ _ (mem_insert_self ..)
    · exact fun b hb => h.meet _ _ (mem_insert_of_mem hb)
  · rintro ⟨f,hf,hq,hr,hh,hw⟩
    choose U L hu using fun i => (hw i i.isLt).2
    let u : Point n → Finset Ω
      | .inl x => f x
      | .inr (i,true) => U i
      | .inr (i,false) => L i
    refine ⟨u,?_,?_,?_⟩
    · rintro (x|⟨i,_|_⟩)
      · exact hf x
      · exact (hu i).2.1
      · exact (hu i).1
    · rintro (x|⟨i,_|_⟩) b hb
      · change b ∈ C.ask (.inl x) at hb
        simp only [ask,mem_union] at hb
        rcases hb with hb|hb
        · split at hb
          · subst x
            rcases mem_insert.mp hb with rfl|hb
            · exact hq
            rw [mem_singleton.mp hb]; exact hr
          · exact (notMem_empty _ hb).elim
        · split at hb
          · next he =>
              rw [show x = Fin.last n from Fin.ext he,mem_singleton.mp hb]; exact hh
          · exact (notMem_empty _ hb).elim
      · rcases mem_insert.mp hb with rfl|hb
        · exact (hu i).2.2.2.2.2.1
        · exact (hu i).2.2.2.2.2.2 b hb
      · rw [mem_singleton.mp hb]; exact (hu i).2.2.2.1
    · rintro (x|⟨i,a⟩) (y|⟨j,b⟩) e
      · have he : x.val = y.val + 1 := e
        let j : Fin n := ⟨y.val,by omega⟩
        rw [show x = j.succ from Fin.ext he,show y = j.castSucc from Fin.ext rfl]
        exact (hw j j.isLt).1
      · obtain ⟨hx,rfl⟩ := (show x.val = j.val+1 ∧ b = true from e)
        rw [show x = j.succ from Fin.ext hx]
        exact (hu j).2.2.1.symm
      · exact False.elim e
      · obtain ⟨rfl,rfl,rfl⟩ := (show i = j ∧ a = true ∧ b = false from e)
        exact (hu i).2.2.2.2.1

end FracDenom.Branch.Contacts
