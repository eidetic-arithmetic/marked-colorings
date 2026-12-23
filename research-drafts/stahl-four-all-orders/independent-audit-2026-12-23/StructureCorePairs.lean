import StructureCoreMaximal

namespace StahlStructure
open StahlFour

structure CenteredClass (n : Nat) where
  center : Fin n
  exceptional : FourSet n
  family : Family n
  offCenter : ∀ s, family s = true → s.val center = true ∨ s = exceptional

def centralFamilies (cs : List (CenteredClass n)) : List (Family n) :=
  cs.map CenteredClass.family

def centerCount (cs : List (CenteredClass n)) (w : Mask n) : Nat :=
  cs.countP (fun c => w c.center)

theorem centered_pair_bound (cs : List (CenteredClass n)) (w : Mask n)
    (s t : FourSet n) (hp : Partitions w s t)
    (h : ∀ c ∈ cs, s ≠ c.exceptional ∧ t ≠ c.exceptional) :
    incidence (centralFamilies cs) s + incidence (centralFamilies cs) t ≤ centerCount cs w := by
  induction cs with
  | nil => simp [centralFamilies,incidence,centerCount]
  | cons c cs ih =>
    have ht := ih (fun c' hc' => h c' (by simp [hc']))
    have he := h c (by simp)
    have hsval : c.family s = true → s.val c.center = true := by
      intro hs; rcases c.offCenter s hs with u | u
      · exact u
      · exact False.elim (he.1 u)
    have htval : c.family t = true → t.val c.center = true := by
      intro hs; rcases c.offCenter t hs with u | u
      · exact u
      · exact False.elim (he.2 u)
    have hd := hp.1 c.center
    have hw := hp.2 c.center
    simp only [centralFamilies, List.map_cons,incidence,centerCount,List.countP_cons] at *
    cases hfs : c.family s <;> cases hft : c.family t <;>
      cases hsv : s.val c.center <;> cases htv : t.val c.center <;>
      cases hww : w c.center <;> simp_all <;> omega

theorem pair_needs_exception (cs : List (CenteredClass n)) (fs : List (Family n))
    (w : Mask n) (s t : FourSet n) (hp : Partitions w s t) (e : Fin n → Nat)
    (hf : ∀ f ∈ fs, Intersecting f)
    (hs : 1 + marked e s ≤ incidence (centralFamilies cs ++ fs) s)
    (ht : 1 + marked e t ≤ incidence (centralFamilies cs ++ fs) t)
    (hdef : centerCount cs w + fs.length < 2 + maskWeight w e) :
    ∃ c ∈ cs, s = c.exceptional ∨ t = c.exceptional := by
  classical
  apply Classical.byContradiction
  intro hh
  have hx : ∀ c ∈ cs, s ≠ c.exceptional ∧ t ≠ c.exceptional :=
    fun c hc => ⟨fun h => hh ⟨c,hc,Or.inl h⟩,fun h => hh ⟨c,hc,Or.inr h⟩⟩
  have hb := centered_pair_bound cs w s t hp hx
  have hr := pair_incidence fs s t hp.1 hf
  have hmark := marked_partition s t hp e
  simp only [incidence,List.countP_append] at hs ht
  change List.countP (fun f => f s) (centralFamilies cs) +
    List.countP (fun f => f t) (centralFamilies cs) ≤ centerCount cs w at hb
  change List.countP (fun f => f s) fs + List.countP (fun f => f t) fs ≤ fs.length at hr
  omega

def Endpoints (ps : List (α × α)) : List α := ps.flatMap (fun p => [p.1,p.2])

theorem split_at_mem (xs : List α) (a : α) (ha : a ∈ xs) :
    ∃ before after, xs = before ++ a :: after := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst x; exact ⟨[],xs,rfl⟩
    · obtain ⟨bs,as,he⟩ := ih h
      exact ⟨x::bs,as,by simp [he]⟩

/-- If the endpoints of a list of pairs are distinct, and every pair
    contains an occurrence from the exception list, the exception list
    is at least as long as the pair list. -/
theorem pairs_le_exceptions (ps : List (α × α)) (es : List α)
    (hn : (Endpoints ps).Nodup)
    (he : ∀ p ∈ ps, p.1 ∈ es ∨ p.2 ∈ es) :
    ps.length ≤ es.length := by
  induction ps generalizing es with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,ha,ham⟩ : ∃ a, (a = p.1 ∨ a = p.2) ∧ a ∈ es := by
      rcases he p (by simp) with h | h
      · exact ⟨p.1,Or.inl rfl,h⟩
      · exact ⟨p.2,Or.inr rfl,h⟩
    obtain ⟨bs,as,hs⟩ := split_at_mem es a ham
    change (p.1 :: p.2 :: Endpoints ps).Nodup at hn
    rw [List.nodup_cons,List.nodup_cons] at hn
    have ha_not : a ∉ Endpoints ps := by
      rcases ha with h | h
      · subst a; exact fun h => hn.1 (by simp [h])
      · subst a; exact hn.2.1
    have hchild : ∀ q ∈ ps, q.1 ∈ bs ++ as ∨ q.2 ∈ bs ++ as := by
      intro q hq
      have hq1 : q.1 ≠ a := by
        intro h; exact ha_not (by
          rw [← h]; exact List.mem_flatMap.mpr ⟨q,hq,by simp⟩)
      have hq2 : q.2 ≠ a := by
        intro h; exact ha_not (by
          rw [← h]; exact List.mem_flatMap.mpr ⟨q,hq,by simp⟩)
      have hh := he q (by simp [hq])
      rw [hs] at hh
      simpa [hq1,hq2] using hh
    have hc := ih (bs ++ as) hn.2.2 hchild
    rw [hs]
    simp only [List.length_append,List.length_cons] at *
    omega

/-- Complement-pair obstruction at the level of actual family palettes;
    no bound on sizes of exceptional families is assumed. -/
theorem complement_capacity (ps : List (FourSet n × FourSet n))
    (hn : (Endpoints ps).Nodup) (w : Mask n)
    (hp : ∀ p ∈ ps, Partitions w p.1 p.2)
    (cs : List (CenteredClass n)) (fs : List (Family n)) (e : Fin n → Nat)
    (hc : Covers (centralFamilies cs ++ fs) 1 e)
    (hdef : centerCount cs w + fs.length < 2 + maskWeight w e) :
    ps.length ≤ cs.length := by
  have he : ∀ p ∈ ps, p.1 ∈ cs.map CenteredClass.exceptional ∨
      p.2 ∈ cs.map CenteredClass.exceptional := by
    intro p hmem
    obtain ⟨c,hm,he⟩ := pair_needs_exception cs fs w p.1 p.2 (hp p hmem) e
      (fun f hf => hc.1 f (List.mem_append.mpr (Or.inr hf))) (hc.2 p.1) (hc.2 p.2) hdef
    rcases he with h | h
    · exact Or.inl (List.mem_map.mpr ⟨c,hm,h.symm⟩)
    · exact Or.inr (List.mem_map.mpr ⟨c,hm,h.symm⟩)
  simpa using pairs_le_exceptions ps (cs.map CenteredClass.exceptional) hn he

#print axioms centered_pair_bound
#print axioms pair_needs_exception
#print axioms complement_capacity
end StahlStructure

