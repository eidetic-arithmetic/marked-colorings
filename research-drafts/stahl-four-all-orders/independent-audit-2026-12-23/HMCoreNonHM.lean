import HMCoreRepresentation

namespace StahlStructure
open StahlFour

noncomputable def hmFlag (f : Family n) : Bool := by
  classical
  exact decide (HMContained f)

theorem hmFlag_true (f : Family n) : hmFlag f = true ↔ HMContained f := by
  classical
  simp [hmFlag]

noncomputable def nonHMCount (fs : List (Family n)) : Nat :=
  (fs.filter (fun f => !(hmFlag f))).length

theorem covers_perm {fs gs : List (Family n)} (h : fs.Perm gs)
    (e : Fin n → Nat) (hc : Covers fs 1 e) : Covers gs 1 e := by
  constructor
  · intro g hg
    exact hc.1 g (h.mem_iff.mpr hg)
  · intro s
    have hinc := h.countP_eq (fun f => f s)
    change incidence fs s = incidence gs s at hinc
    rw [← hinc]
    exact hc.2 s

/-- No residual marked cover on the original finite frontier can have
    fewer than two classes outside actual HM templates.  Palette
    occurrences, not distinct family values, are counted. -/
theorem at_least_two_nonHM (hn : 8 ≤ n) (fs : List (Family n))
    (e : Fin n → Nat) (hc : Covers fs 1 e)
    (ht : fs.length + 7 = n + weight e) (hsize : fs.length ≤ 35) :
    2 ≤ nonHMCount fs := by
  classical
  apply Classical.byContradiction
  intro hbad
  let good := fs.filter hmFlag
  let bad := fs.filter (fun f => !(hmFlag f))
  have hp : (good ++ bad).Perm fs := List.filter_append_perm hmFlag fs
  have hl := hp.length_eq
  simp only [List.length_append] at hl
  have hg : ∀ f ∈ good, HMContained f :=
    fun f hf => (hmFlag_true f).mp (List.mem_filter.mp hf).2
  have hsmall : bad.length ≤ 1 := by
    change ¬ 2 ≤ bad.length at hbad
    omega
  have hc' := covers_perm hp.symm e hc
  by_cases hz : bad.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero hz
    have hpos : 0 < good.length := by omega
    cases he : good with
    | nil => simp [he] at hpos
    | cons f xs =>
      have hpx : (f::xs).Perm (xs ++ [f]) := by
        simpa using (List.perm_append_comm (l₁ := [f]) (l₂ := xs))
      have hh : Covers (f::xs) 1 e := by simpa [he,hnil] using hc'
      have hx := covers_perm hpx e hh
      have hHM : ∀ g ∈ xs, HMContained g := by
        intro g hmem
        apply hg g
        rw [he]
        simp [hmem]
      simp only [he,List.length_cons] at hl
      exact hm_eight_obstruction hn xs f e hHM hx (by omega) (by omega)
  · have hone : bad.length = 1 := by omega
    obtain ⟨f,hf⟩ := List.length_eq_one_iff.mp hone
    rw [hf] at hc'
    exact hm_eight_obstruction hn good f e hg hc' (by omega) (by omega)

#print axioms covers_perm
#print axioms at_least_two_nonHM
end StahlStructure
