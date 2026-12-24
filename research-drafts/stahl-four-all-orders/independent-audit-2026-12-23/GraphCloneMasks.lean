import GraphCloneSets
import StructureCore
namespace StahlGraphClone
open StahlFour StahlStructure StahlPrices

/-- Canonical ordered subset of a nodup list is determined by membership. -/
theorem sublist_eq_filter (xs ys : List α) (hn : xs.Nodup) (hs : ys.Sublist xs)
    (p : α → Bool) (h : ∀ x ∈ xs, x ∈ ys ↔ p x = true) :
    ys = xs.filter p := by
  induction hs with
  | slnil => rfl
  | @cons ys xs a hs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have hpa : p a = false := by
      cases hp : p a with
      | false => rfl
      | true => exact False.elim (ha (hs.subset ((h a (by simp)).mpr hp)))
    have hh : ∀ x ∈ xs, x ∈ ys ↔ p x = true := fun x hx => h x (by simp [hx])
    simp only [List.filter_cons,hpa,Bool.false_eq_true,ite_false]
    exact ih ht hh
  | @cons_cons ys xs a hs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have hpa : p a = true := (h a (by simp)).mp (by simp)
    have hh : ∀ x ∈ xs, x ∈ ys ↔ p x = true := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      have h' := h x (by simp [hx])
      simpa [hne] using h'
    simp only [List.filter_cons,hpa,ite_true]
    rw [ih ht hh]

def independentFourLists (adj : Fin n → Fin n → Bool) (xs : List (Fin n)) :=
  cliqueLists (fun u v => !(adj u v)) (fun _ => true) xs 4

def independentMaskOf (adj : Fin n → Fin n → Bool) (xs : List (Fin n))
    (hn : xs.Nodup) (ys : {ys // ys ∈ independentFourLists adj xs}) : FourSet n :=
  fromNodes ys.val
    (((cliqueLists_spec _ _ _ _ _).mp ys.property).1.nodup hn)
    (((cliqueLists_spec _ _ _ _ _).mp ys.property).2.1)

def independentFourMasks (adj : Fin n → Fin n → Bool) (xs : List (Fin n))
    (hn : xs.Nodup) : List (FourSet n) :=
  (independentFourLists adj xs).attach.map (independentMaskOf adj xs hn)

theorem independentMaskOf_injective (adj : Fin n → Fin n → Bool) (xs : List (Fin n))
    (hn : xs.Nodup) : Function.Injective (independentMaskOf adj xs hn) := by
  intro ys zs he
  have hy := ((cliqueLists_spec _ _ _ _ _).mp ys.property).1
  have hz := ((cliqueLists_spec _ _ _ _ _).mp zs.property).1
  have hs : ∀ i, i ∈ ys.val ↔ i ∈ zs.val := by
    intro i
    change fromNodes _ _ _ = fromNodes _ _ _ at he
    have hm := congrArg (fun s : FourSet n => s.val i) he
    change ys.val.contains i = zs.val.contains i at hm
    exact List.contains_iff_mem.symm.trans ((congrArg (· = true) hm).to_iff.trans List.contains_iff_mem)
  apply Subtype.ext
  let p : Fin n → Bool := fun i => ys.val.contains i
  have h1 := sublist_eq_filter xs ys.val hn hy p (by
    intro i hi
    exact List.contains_iff_mem.symm)
  have h2 := sublist_eq_filter xs zs.val hn hz p (by
    intro i hi
    exact (hs i).symm.trans List.contains_iff_mem.symm)
  exact h1.trans h2.symm

theorem independentFourMasks_nodup (adj : Fin n → Fin n → Bool) (xs : List (Fin n))
    (hn : xs.Nodup) : (independentFourMasks adj xs hn).Nodup := by
  unfold independentFourMasks
  apply nodup_map_injective _ (independentMaskOf_injective adj xs hn)
  have h : ((independentFourLists adj xs).attach.map Subtype.val).Nodup := by
    rw [List.attach_map_subtype_val]
    exact cliqueLists_nodup _ _ _ _ hn
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map] at h
  exact h.imp (fun heq he => heq (congrArg Subtype.val he))

theorem independentFourMasks_length (adj : Fin n → Fin n → Bool) (xs : List (Fin n))
    (hn : xs.Nodup) :
    (independentFourMasks adj xs hn).length = (independentFourLists adj xs).length := by
  simp [independentFourMasks]

theorem independentFourMasks_spec (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v = adj v u) (loop : ∀ v, adj v v = false)
    (xs : List (Fin n)) (hn : xs.Nodup) (s : FourSet n) :
    s ∈ independentFourMasks adj xs hn ↔
      (∀ i, s.val i = true → i ∈ xs) ∧
      (∀ i j, s.val i = true → s.val j = true → adj i j = false) := by
  constructor
  · intro h
    obtain ⟨ys,_,he⟩ := List.mem_map.mp h
    subst s
    obtain ⟨hs,hl,hpair,ha⟩ := (cliqueLists_spec _ _ _ _ _).mp ys.property
    change ys.val.Pairwise (fun u v => (!(adj u v)) = true) at hpair
    have hpair' : ys.val.Pairwise (fun u v => adj u v = false) := by
      simpa using hpair
    have hflip : ys.val.Pairwise (flip (fun u v => adj u v = false)) :=
      hpair'.imp (fun {u v} h => (sym v u).trans h)
    have hi : ∀ i, (independentMaskOf adj xs hn ys).val i = true ↔ i ∈ ys.val :=
      fun i => fromNodes_mem _ _ _ i
    refine ⟨fun i hi' => hs.subset ((hi i).mp hi'),?_⟩
    intro i j hi' hj'
    exact hpair'.forall_of_forall_of_flip (fun x _ => loop x) hflip ((hi i).mp hi') ((hi j).mp hj')
  · intro h
    let ys := xs.filter s.val
    have hs : ys.Sublist xs := List.filter_sublist
    have hy : ys.Nodup := hs.nodup hn
    have hm : ∀ i, i ∈ ys ↔ s.val i = true := by
      intro i
      constructor
      · intro hi
        exact (List.mem_filter.mp hi).2
      · intro hi
        exact List.mem_filter.mpr ⟨h.1 i hi,hi⟩
    have he : nodeMask ys = s.val := by
      funext i
      cases hi : s.val i with
      | true => exact List.contains_iff_mem.mpr ((hm i).mpr hi)
      | false =>
        have hnmem : i ∉ ys := by
          intro hh
          have := (hm i).mp hh
          simp [hi] at this
        cases hc : nodeMask ys i with
        | false => rfl
        | true => exact False.elim (hnmem (List.contains_iff_mem.mp hc))
    have hlen : ys.length = 4 := by
      rw [← nodeMask_card ys hy,he,s.property]
    have hp : ys.Pairwise (fun u v => (!(adj u v)) = true) := by
      apply List.pairwise_of_forall_mem_list
      intro i hi j hj
      simp [h.2 i j ((hm i).mp hi) ((hm j).mp hj)]
    have hc : ys ∈ independentFourLists adj xs :=
      (cliqueLists_spec _ _ _ _ _).mpr ⟨hs,hlen,hp,fun _ _ => rfl⟩
    let zs : {ys // ys ∈ independentFourLists adj xs} := ⟨ys,hc⟩
    apply List.mem_map.mpr
    refine ⟨zs,List.mem_attach _ zs,?_⟩
    exact Subtype.ext he

/-- The exact numeric floor applied to bona fide FourSet masks. -/
theorem graph_floorPrice_masks (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v = adj v u) (xs : List (Fin n)) (hn : xs.Nodup) (p : Nat) :
    floorPrice xs.length p ≤ 100 * (independentFourMasks adj xs hn).length +
      p * (cliqueLists adj (fun _ => true) xs 2).length := by
  rw [independentFourMasks_length]
  exact graph_floorPrice_sets adj sym xs p

#print axioms sublist_eq_filter
#print axioms independentMaskOf_injective
#print axioms independentFourMasks_nodup
#print axioms independentFourMasks_length
#print axioms independentFourMasks_spec
#print axioms graph_floorPrice_masks
end StahlGraphClone
