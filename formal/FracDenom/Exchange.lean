/-
Changing all prescribed intersections in parallel. A single unused
symbol serves every modified closed neighborhood.
-/
import FracDenom.RoundPolytope

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I Ω : Type} {G : SimpleGraph V} {a v : V} {b : I → V}
  {n s d : ℕ} {z w : I → ℕ}

namespace Fold
variable [DecidableEq Ω]

lemma exchange_size {C : Finset Ω} {u t : Ω} (hu : u ∈ C) (ht : t ∉ C) :
    (insert t (C.erase u)).card = C.card := by
  rw [Finset.card_insert_of_notMem (fun h => ht (mem_of_mem_erase h)),
    Finset.card_erase_add_one hu]

/-- Put a desired new symbol at v. Move all its occurrences among
the neighbors of v to a spare symbol. The new symbol may itself be
the spare, in which case the second step is vacuous. -/
theorem exchange (f : Fold G Ω s) {r : Ω} (hr : ∀ x, r ∉ f.colors x)
    {u t : Ω} (hu : u ∈ f.colors v) (ht : t ∉ f.colors v) :
    ∃ g : Fold G Ω s, g.colors v = insert t ((f.colors v).erase u) ∧
      ∀ x, ¬ Touch G v x → g.colors x = f.colors x := by
  classical
  let F := fun x => if v = x then insert t ((f.colors v).erase u)
    else if G.Adj v x ∧ t ∈ f.colors x then insert r ((f.colors x).erase t)
    else f.colors x
  have size (x) : (F x).card = s := by
    dsimp only [F]
    split
    · rw [exchange_size hu ht, f.size]
    split
    · next h => rw [exchange_size h.2 (hr x),f.size]
    · exact f.size x
  have noncenter {x : V} (hx : v ≠ x) {c : Ω} (h : c ∈ F x) :
      (c ∈ f.colors x ∧ (G.Adj v x → c ≠ t)) ∨
      (c = r ∧ t ∈ f.colors x) := by
    simp only [F,ite_eq_right hx] at h
    split at h
    · next e =>
        rcases mem_insert.mp h with rfl|h
        · exact Or.inr ⟨rfl,e.2⟩
        · exact Or.inl ⟨mem_of_mem_erase h,fun _ => (mem_erase.mp h).1⟩
    · next e =>
        exact Or.inl ⟨h,fun h' he => e ⟨h',he ▸ h⟩⟩
  have center {x : V} (h : G.Adj v x) : Disjoint (F v) (F x) := by
    rw [Finset.disjoint_left]
    intro c hv hx
    simp only [F,ite_eq_left rfl,mem_insert,mem_erase] at hv
    rcases noncenter h.ne hx with ⟨hc,he⟩ | ⟨rfl,he⟩
    · rcases hv with rfl|hv
      · exact he h rfl
      · exact Finset.disjoint_left.mp (f.separate h) hv.2 hc
    · rcases hv with rfl|hv
      · exact hr x he
      · exact hr v hv.2
  have sep : ∀ ⦃x y⦄, G.Adj x y → Disjoint (F x) (F y) := by
    intro x y h
    by_cases hx : v = x
    · subst x; exact center h
    by_cases hy : v = y
    · subst y; exact (center h.symm).symm
    rw [Finset.disjoint_left]
    intro c hc hd
    have e : ∀ ⦃q : Ω⦄, q ∈ f.colors x → q ∉ f.colors y := Finset.disjoint_left.mp (f.separate h)
    rcases noncenter hx hc with ⟨hc,-⟩|⟨hcr,hco⟩ <;>
      rcases noncenter hy hd with ⟨hd,-⟩|⟨he,hd⟩
    · exact e hc hd
    · exact hr x (he ▸ hc)
    · exact hr y (hcr ▸ hd)
    · exact e hco hd
  refine ⟨⟨F,size,sep⟩,ite_eq_left rfl,fun x hx => ?_⟩
  exact (ite_eq_right (fun he => hx (Or.inl he))).trans (ite_eq_right (fun he => hx (Or.inr he.1)))

variable [Fintype Ω]

/-- Any change of at most one in the overlap with a distant vertex
uses one unused symbol and leaves all distant vertices unchanged. -/
theorem change_one (f : Fold G Ω s) {r : Ω} (hr : ∀ x, r ∉ f.colors x)
    (ha : ¬ Touch G v a) (k : ℕ) (hk : k ≤ s)
    (h₁ : f.joint a v ≤ k + 1) (h₂ : k ≤ f.joint a v + 1) :
    ∃ g : Fold G Ω s, g.joint a v = k ∧ ∀ x, ¬ Touch G v x → g.colors x = f.colors x := by
  rcases lt_trichotomy (f.joint a v) k with h|h|h
  · have hA : (f.colors a ∩ f.colors v).card < (f.colors a).card :=
      h.trans_le (hk.trans_eq (f.size a).symm)
    have hB : (f.colors a ∩ f.colors v).card < (f.colors v).card :=
      h.trans_le (hk.trans_eq (f.size v).symm)
    obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card hA
    obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card hB
    obtain ⟨g,hg,hf⟩ := f.exchange hr hu (fun he => ht' (mem_inter.mpr ⟨ht,he⟩))
    refine ⟨g,?_,hf⟩
    have hi : f.colors a ∩ insert t ((f.colors v).erase u) =
        insert t (f.colors a ∩ f.colors v) := by
      have hna : u ∉ f.colors a := fun h => hu' (mem_inter.mpr ⟨h,hu⟩)
      ext c
      simp only [mem_inter,mem_insert,mem_erase]
      grind
    rw [joint,hf _ ha,hg,hi,Finset.card_insert_of_notMem ht']
    exact le_antisymm h h₂
  · exact ⟨f,h,fun _ _ => rfl⟩
  · obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (f.colors a ∩ f.colors v).card from
      Nat.zero_lt_of_lt h)
    obtain ⟨g,hg,hf⟩ := f.exchange hr (mem_inter.mp hu).2 (hr v)
    refine ⟨g,?_,hf⟩
    have hi : f.colors a ∩ insert r ((f.colors v).erase u) =
        (f.colors a ∩ f.colors v).erase u := by
      ext c
      have := hr a
      simp only [mem_inter,mem_insert,mem_erase]
      grind
    rw [joint,hf _ ha,hg,hi,Finset.card_erase_of_mem hu]
    change f.joint a v - 1 = k
    omega

def extend (f : Fold G Ω s) : Fold G (Option Ω) s where
  colors x := (f.colors x).map Function.Embedding.some
  size x := (card_map _).trans (f.size x)
  separate _ _ h := (Finset.disjoint_map _).mpr (f.separate h)

lemma fresh (f : Fold G Ω s) (x : V) : none ∉ f.extend.colors x := by
  simp [extend]

lemma joint_extend (f : Fold G Ω s) : f.extend.joint a v = f.joint a v := by
  simp only [joint,extend,← Finset.map_inter,card_map]

/-- Combine modifications supported in separated closed neighborhoods. -/
theorem combine (f : Fold G Ω s) (h : Ports G a b) (g : I → Fold G Ω s)
    (hs : ∀ i x, ¬ Touch G (b i) x → (g i).colors x = f.colors x) :
    ∃ l : Fold G Ω s, ∀ i, l.joint a (b i) = (g i).joint a (b i) := by
  classical
  let F := fun x => if hx : ∃ i, Touch G (b i) x then (g hx.choose).colors x else f.colors x
  have old (x : V) (hx : ¬ ∃ i, Touch G (b i) x) : F x = f.colors x := by
    simp [F,hx]
  have at_port {i : I} {x : V} (hx : Touch G (b i) x) : F x = (g i).colors x := by
    have he : ∃ j, Touch G (b j) x := ⟨i,hx⟩
    have hi : he.choose = i := by
      by_contra hne; exact h.apart hne he.choose_spec hx (Or.inl rfl)
    simp [F,he,hi]
  have nb {i : I} {x y : V} (hx : Touch G (b i) x) (e : G.Adj x y) :
      F y = (g i).colors y := by
    by_cases hy : Touch G (b i) y
    · exact at_port hy
    rw [hs i y hy]
    apply old
    rintro ⟨j,hj⟩
    exact h.apart (show i ≠ j from fun he => hy (he.symm ▸ hj)) hx hj (Or.inr e)
  have size (x : V) : (F x).card = s := by
    dsimp only [F]
    split <;> exact Fold.size _ _
  have sep : ∀ ⦃x y⦄, G.Adj x y → Disjoint (F x) (F y) := by
    intro x y e
    by_cases hx : ∃ i, Touch G (b i) x
    · obtain ⟨i,hi⟩ := hx
      rw [at_port hi,nb hi e]
      exact (g i).separate e
    by_cases hy : ∃ i, Touch G (b i) y
    · obtain ⟨i,hi⟩ := hy
      rw [at_port hi,nb hi e.symm]
      exact (g i).separate e
    rw [old x hx,old y hy]
    exact f.separate e
  refine ⟨⟨F,size,sep⟩,fun i => ?_⟩
  change (F a ∩ F (b i)).card = _
  rw [at_port (i := i) (Or.inl rfl),old a (not_exists.mpr h.away),← hs i a (h.away i)]
  rfl

end Fold

lemma Occurs.bounded (h : Occurs G a b s n z) (i : I) : z i ≤ s := by
  obtain ⟨Ω,_,_,f,-,hf⟩ := h
  rw [← hf]; exact f.joint_le _ _

/-- One step in the maximum norm, at any palette size. -/
theorem Occurs.step (hz : Occurs G a b s n z) (h : Ports G a b)
    (hw : ∀ i, w i ≤ s) (h₁ : ∀ i, z i ≤ w i + 1) (h₂ : ∀ i, w i ≤ z i + 1) :
    Occurs G a b s (n+1) w := by
  obtain ⟨Ω,_,_,f,rfl,hf⟩ := hz
  choose g hg hs using fun i => f.extend.change_one f.fresh (h.away i) (w i) (hw i)
    (by rw [f.joint_extend,hf]; exact h₁ i) (by rw [f.joint_extend,hf]; exact h₂ i)
  obtain ⟨l,hl⟩ := f.extend.combine h g hs
  exact ⟨_,inferInstance,inferInstance,l,Fintype.card_option,fun i => (hl i).trans (hg i)⟩

/-- Moving prescribed overlaps by at most d costs at most d extra symbols,
regardless of the number of overlaps. -/
theorem Occurs.move (hz : Occurs G a b s n z) (h : Ports G a b)
    (hw : ∀ i, w i ≤ s) (h₁ : ∀ i, z i ≤ w i + d) (h₂ : ∀ i, w i ≤ z i + d) :
    Occurs G a b s (n+d) w := by
  induction d generalizing w with
  | zero =>
    have he : z = w := funext fun i => by have := h₁ i; have := h₂ i; omega
    exact he ▸ hz
  | succ d ih =>
    let m := fun i => max (z i - d) (min (z i + d) (w i))
    have h₃ (i) := hz.bounded i
    have hm : Occurs G a b s (n+d) m := by
      apply ih
      · intro i; dsimp [m]; have := h₃ i; have := hw i; omega
      · intro i; dsimp [m]; omega
      · intro i; dsimp [m]; omega
    refine hm.step h hw (fun i => ?_) (fun i => ?_) <;>
      dsimp [m] <;> have := h₁ i <;> have := h₂ i <;> omega

theorem LeastPalette.lipschitz {k : ℕ} (hz : LeastPalette G a b s z n)
    (hw : LeastPalette G a b s w k) (h : Ports G a b)
    (h₁ : ∀ i, z i ≤ w i + d) (h₂ : ∀ i, w i ≤ z i + d) :
    n ≤ k + d ∧ k ≤ n + d :=
  ⟨hz.2 _ (hw.1.move h hz.1.bounded h₂ h₁),hw.2 _ (hz.1.move h hw.1.bounded h₁ h₂)⟩

theorem Ports.finite [Fintype V] (h : Ports G a b) (hw : ∀ i, w i ≤ s) :
    ∃! n, LeastPalette G a b s w n := by
  classical
  let f : Fold G (V × Fin s) s := {
    colors := fun x => univ.map ⟨fun y => (x,y),fun _ _ he => congrArg Prod.snd he⟩
    size := fun x => by rw [card_map,card_univ,Fintype.card_fin]
    separate := by
      intro x y e
      rw [Finset.disjoint_left]
      intro c hc hd
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hc
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hd
      exact e.ne (congrArg Prod.fst (hi.trans hj.symm)) }
  have hz : Occurs G a b s (Fintype.card (V × Fin s)) (fun i => f.joint a (b i)) :=
    ⟨_,inferInstance,inferInstance,f,rfl,fun _ => rfl⟩
  have he : ∃ n, Occurs G a b s n w :=
    ⟨_, hz.move (d := s) h hw (fun i => (hz.bounded i).trans (Nat.le_add_left _ _))
      (fun i => (hw i).trans (Nat.le_add_left _ _))⟩
  exact ⟨Nat.find he,⟨Nat.find_spec he,fun _ => Nat.find_min' he⟩,
    fun _ hn => le_antisymm (hn.2 _ (Nat.find_spec he)) (Nat.find_min' he hn.1)⟩

/-- Round toward the target count. -/
lemma Near.toward {x : ℝ} (hx : 0 ≤ x) (h : |x - (n : ℝ)| < (d : ℝ) + 1) :
    ∃ k, Near x k ∧ k ≤ n + d ∧ n ≤ k + d := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  rcases le_total (n : ℝ) x with e|e
  · refine ⟨⌊x⌋₊, Near.floor hx, ?_, ?_⟩
    · have hu' : (⌊x⌋₊ : ℝ) < n + (d : ℝ) + 1 := by linarith [Nat.floor_le hx]
      have : ⌊x⌋₊ < n + d + 1 := by exact_mod_cast hu'
      omega
    · exact (Nat.le_floor e).trans (Nat.le_add_right _ _)
  · refine ⟨⌈x⌉₊,Near.ceil hx,(Nat.ceil_le.mpr e).trans (Nat.le_add_right _ _),?_⟩
    have hl' : (n : ℝ) < (⌈x⌉₊ : ℝ) + d + 1 := by linarith [Nat.le_ceil x]
    have : n < ⌈x⌉₊ + d + 1 := by exact_mod_cast hl'
    omega

theorem Rounds.nearby [Fintype V] [DecidableEq V] (h : Rounds G a b)
    (f : FracColoring G) (hf : f.weight = 3)
    (hw : ∀ i, w i ≤ s)
    (hd : ∀ i, |(s : ℝ) * eventMass f.w {a} {b i} - w i| < (d : ℝ) + 1) :
    Occurs G a b s (3*s+1+d) w := by
  choose z hz h₁ h₂ using fun i => Near.toward
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => f.nonneg _)) (hd i)
  exact (h.spare f hf s z hz).move h.ports hw h₁ h₂

end FracDenom
