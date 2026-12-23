import StructureCorePairs

namespace StahlStructure
open StahlFour

/-- The 35 complementary pairs of four-sets in an eight-point ground
    set, choosing the endpoint containing point 0 first. -/
def canonPairs : List (List (Fin 8) × List (Fin 8)) :=
[([0,1,2,3],[4,5,6,7]),
 ([0,1,2,4],[3,5,6,7]),
 ([0,1,2,5],[3,4,6,7]),
 ([0,1,2,6],[3,4,5,7]),
 ([0,1,2,7],[3,4,5,6]),
 ([0,1,3,4],[2,5,6,7]),
 ([0,1,3,5],[2,4,6,7]),
 ([0,1,3,6],[2,4,5,7]),
 ([0,1,3,7],[2,4,5,6]),
 ([0,1,4,5],[2,3,6,7]),
 ([0,1,4,6],[2,3,5,7]),
 ([0,1,4,7],[2,3,5,6]),
 ([0,1,5,6],[2,3,4,7]),
 ([0,1,5,7],[2,3,4,6]),
 ([0,1,6,7],[2,3,4,5]),
 ([0,2,3,4],[1,5,6,7]),
 ([0,2,3,5],[1,4,6,7]),
 ([0,2,3,6],[1,4,5,7]),
 ([0,2,3,7],[1,4,5,6]),
 ([0,2,4,5],[1,3,6,7]),
 ([0,2,4,6],[1,3,5,7]),
 ([0,2,4,7],[1,3,5,6]),
 ([0,2,5,6],[1,3,4,7]),
 ([0,2,5,7],[1,3,4,6]),
 ([0,2,6,7],[1,3,4,5]),
 ([0,3,4,5],[1,2,6,7]),
 ([0,3,4,6],[1,2,5,7]),
 ([0,3,4,7],[1,2,5,6]),
 ([0,3,5,6],[1,2,4,7]),
 ([0,3,5,7],[1,2,4,6]),
 ([0,3,6,7],[1,2,4,5]),
 ([0,4,5,6],[1,2,3,7]),
 ([0,4,5,7],[1,2,3,6]),
 ([0,4,6,7],[1,2,3,5]),
 ([0,5,6,7],[1,2,3,4])]

def GoodList (xs : List (Fin 8)) : Prop := xs.Nodup ∧ xs.length = 4
instance (xs : List (Fin 8)) : Decidable (GoodList xs) := inferInstanceAs (Decidable (_ ∧ _))

def GoodPair (p : List (Fin 8) × List (Fin 8)) : Prop :=
  GoodList p.1 ∧ GoodList p.2 ∧ (p.1 ++ p.2).Nodup ∧
    ∀ i ∈ List.finRange 8, i ∈ p.1 ++ p.2
instance (p : List (Fin 8) × List (Fin 8)) : Decidable (GoodPair p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def signature (xs : List (Fin 8)) : List Bool :=
  (List.finRange 8).map (fun i => xs.contains i)

theorem canon_count : canonPairs.length = 35 := by decide
theorem canon_good : ∀ p ∈ canonPairs, GoodPair p := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem canon_distinct : ((Endpoints canonPairs).map signature).Nodup := by decide

theorem endpoint_good (xs : List (Fin 8)) (hx : xs ∈ Endpoints canonPairs) :
    GoodList xs := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hx
  have hg := canon_good p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h <;> subst xs
  · exact hg.1
  · exact hg.2.1

def liftNodes (j : Fin 8 → Fin n) (hj : Function.Injective j)
    (xs : List (Fin 8)) : FourSet n :=
  if h : GoodList xs then
    fromNodes (xs.map j) (nodup_map_injective j hj xs h.1) (by simpa using h.2)
  else
    fromNodes ([0,1,2,3].map j) (nodup_map_injective j hj _ (by decide)) rfl

theorem liftNodes_member (j : Fin 8 → Fin n) (hj : Function.Injective j)
    (xs : List (Fin 8)) (h : GoodList xs) (x : Fin n) :
    (liftNodes j hj xs).val x = true ↔ x ∈ xs.map j := by
  simp only [liftNodes,dif_pos h,fromNodes_mem]

theorem liftNodes_member_image (j : Fin 8 → Fin n) (hj : Function.Injective j)
    (xs : List (Fin 8)) (h : GoodList xs) (i : Fin 8) :
    (liftNodes j hj xs).val (j i) = true ↔ i ∈ xs := by
  rw [liftNodes_member j hj xs h (j i)]
  constructor
  · intro hh
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hh
    exact (hj he) ▸ ha
  · intro hm; exact List.mem_map.mpr ⟨i,hm,rfl⟩

theorem equal_lift_equal_signature (j : Fin 8 → Fin n) (hj : Function.Injective j)
    (xs ys : List (Fin 8)) (hx : GoodList xs) (hy : GoodList ys)
    (h : liftNodes j hj xs = liftNodes j hj ys) : signature xs = signature ys := by
  unfold signature
  apply List.map_inj_left.mpr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem,
    ← liftNodes_member_image j hj xs hx i, ← liftNodes_member_image j hj ys hy i,h]

def eightMask (j : Fin 8 → Fin n) : Mask n :=
  nodeMask ((List.finRange 8).map j)

def liftedPairs (j : Fin 8 → Fin n) (hj : Function.Injective j) :
    List (FourSet n × FourSet n) :=
  canonPairs.map (fun p => (liftNodes j hj p.1,liftNodes j hj p.2))

theorem lifted_count (j : Fin 8 → Fin n) (hj : Function.Injective j) :
    (liftedPairs j hj).length = 35 := by simp [liftedPairs,canon_count]

theorem lifted_nodup (j : Fin 8 → Fin n) (hj : Function.Injective j) :
    (Endpoints (liftedPairs j hj)).Nodup := by
  have hs : (Endpoints canonPairs).Pairwise (fun a b => signature a ≠ signature b) :=
    List.pairwise_map.mp canon_distinct
  have h := hs.imp_of_mem (S := fun a b => liftNodes j hj a ≠ liftNodes j hj b)
    (fun ha hb hab h => hab (equal_lift_equal_signature j hj _ _
      (endpoint_good _ ha) (endpoint_good _ hb) h))
  have hh : ((Endpoints canonPairs).map (liftNodes j hj)).Nodup := List.pairwise_map.mpr h
  simpa only [Endpoints,liftedPairs,List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil] using hh

theorem lifted_partition (j : Fin 8 → Fin n) (hj : Function.Injective j)
    (p : FourSet n × FourSet n) (hp : p ∈ liftedPairs j hj) :
    Partitions (eightMask j) p.1 p.2 := by
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
  subst p
  have hg := canon_good q hq
  have hn := List.nodup_append.mp hg.2.2.1
  constructor
  · intro i hi
    obtain ⟨a,ha,hea⟩ := List.mem_map.mp ((liftNodes_member j hj _ hg.1 i).mp hi.1)
    obtain ⟨b,hb,heb⟩ := List.mem_map.mp ((liftNodes_member j hj _ hg.2.1 i).mp hi.2)
    have hab : a = b := hj (hea.trans heb.symm)
    exact hn.2.2 a ha b hb hab
  · intro i
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true,liftNodes_member j hj _ hg.1 i,liftNodes_member j hj _ hg.2.1 i]
    change (i ∈ q.1.map j ∨ i ∈ q.2.map j) ↔ ((List.finRange 8).map j).contains i = true
    rw [List.contains_iff_mem]
    constructor
    · intro hh; rcases hh with h | h <;> obtain ⟨a,_,ha⟩ := List.mem_map.mp h <;>
        exact List.mem_map.mpr ⟨a,List.mem_finRange a,ha⟩
    · intro h
      obtain ⟨a,ha,he⟩ := List.mem_map.mp h
      have hw := hg.2.2.2 a ha
      rcases List.mem_append.mp hw with h | h
      · exact Or.inl (List.mem_map.mpr ⟨a,h,he⟩)
      · exact Or.inr (List.mem_map.mpr ⟨a,h,he⟩)

/-- The structural eight-point contradiction: if the demand surplus
    beats all centered regular contributions and the other classes on
    an actual eight-point injection, at least 35 centered classes are
    necessary. This includes the manuscript's one-non-HM case once the
    eight-point signed center subset has been selected. -/
theorem thirtyfive_exceptions (j : Fin 8 → Fin n) (hj : Function.Injective j)
    (cs : List (CenteredClass n)) (fs : List (Family n)) (e : Fin n → Nat)
    (hc : Covers (centralFamilies cs ++ fs) 1 e)
    (hdef : centerCount cs (eightMask j) + fs.length < 2 + maskWeight (eightMask j) e) :
    35 ≤ cs.length := by
  have h := complement_capacity (liftedPairs j hj) (lifted_nodup j hj)
    (eightMask j) (lifted_partition j hj) cs fs e hc hdef
  simpa [lifted_count] using h

#print axioms canon_count
#print axioms canon_good
#print axioms canon_distinct
#print axioms lifted_nodup
#print axioms lifted_partition
#print axioms thirtyfive_exceptions
end StahlStructure

