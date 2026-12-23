import CNFMoreCases

namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP

/-- A relabeling of ground points, with an actual inverse. No Mathlib needed. -/
structure PointRelabel (n : Nat) where
  f : Fin n → Fin n
  g : Fin n → Fin n
  gf : ∀ i, g (f i) = i
  fg : ∀ i, f (g i) = i

def PointRelabel.symm (p : PointRelabel n) : PointRelabel n :=
  ⟨p.g,p.f,p.fg,p.gf⟩

def PointRelabel.identity (n : Nat) : PointRelabel n :=
  ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def PointRelabel.comp (p q : PointRelabel n) : PointRelabel n :=
  ⟨fun i => q.f (p.f i), fun i => p.g (q.g i),
    by intro i; simp [q.gf,p.gf], by intro i; simp [p.fg,q.fg]⟩

def swapPoint (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem swapPoint_inv (a b i : Fin n) :
    swapPoint a b (swapPoint a b i) = i := by
  by_cases hab : a=b
  · subst b
    unfold swapPoint
    split <;> simp_all
  · by_cases hia : i=a
    · subst i; simp [swapPoint, Ne.symm hab]
    · by_cases hib : i=b
      · subst i; simp [swapPoint, hia]
      · simp [swapPoint, hia, hib]

def PointRelabel.swap (a b : Fin n) : PointRelabel n :=
  ⟨swapPoint a b,swapPoint a b,swapPoint_inv a b,swapPoint_inv a b⟩

theorem relabel_finRange (p : PointRelabel n) :
    ((List.finRange n).map p.f).Perm (List.finRange n) := by
  have hnd : ((List.finRange n).map p.f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply (List.nodup_finRange n).imp
    intro a b hab he
    exact hab (by rw [← p.gf a, ← p.gf b, he])
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr
  intro i
  constructor
  · intro _
    exact List.mem_finRange i
  · intro _
    exact List.mem_map.mpr ⟨p.g i,List.mem_finRange _,p.fg i⟩

/-- Pull a four-set in the original labels back to the canonical labels.
    Cardinality four is preserved by the finRange permutation. -/
def pull (p : PointRelabel n) (s : FourSet n) : FourSet n :=
  ⟨fun i => s.val (p.f i), by
    have hp := (relabel_finRange p).countP_eq s.val
    rw [List.countP_map] at hp
    exact hp.trans s.property⟩

theorem pull_inverse (p : PointRelabel n) (s : FourSet n) :
    pull p (pull p.symm s) = s := by
  apply Subtype.ext
  funext i
  exact congrArg s.val (p.gf i)

theorem pull_inverse' (p : PointRelabel n) (s : FourSet n) :
    pull p.symm (pull p s) = s :=
  pull_inverse p.symm s

theorem pull_disjoint (p : PointRelabel n) (s t : FourSet n) :
    Disjoint s t → Disjoint (pull p s) (pull p t) := by
  intro h i hi
  exact h (p.f i) hi

theorem disjoint_pull_iff (p : PointRelabel n) (s t : FourSet n) :
    Disjoint (pull p s) (pull p t) ↔ Disjoint s t := by
  constructor
  · intro h
    have h' := pull_disjoint p.symm _ _ h
    rwa [pull_inverse', pull_inverse'] at h'
  · exact pull_disjoint p s t

/-- Bring every palette family to canonical labels; same number of names. -/
def canonicalPalette (p : PointRelabel n) (fs : List (Family n)) : List (Family n) :=
  fs.map (fun F s => F (pull p.symm s))

theorem canonicalPalette_intersecting (p : PointRelabel n)
    (fs : List (Family n)) (hc : ∀ F ∈ fs, Intersecting F) :
    ∀ F ∈ canonicalPalette p fs, Intersecting F := by
  intro F hF s t hs ht
  obtain ⟨G,hg,he⟩ := List.mem_map.mp hF
  subst F
  obtain ⟨i,hi⟩ := hc G hg (pull p.symm s) (pull p.symm t) hs ht
  exact ⟨p.g i, hi⟩

theorem canonicalPalette_incidence (p : PointRelabel n) (fs : List (Family n))
    (s : FourSet n) :
    incidence (canonicalPalette p fs) s = incidence fs (pull p.symm s) := by
  simp [canonicalPalette,incidence,List.countP_map,Function.comp_def]

/-- Each mark and each individual loss support is transported by relabeling.
    Because lists are mapped, repeated pair losses are not silently deduplicated. -/
def mapMarks (p : PointRelabel 11) (marks : List (Fin 11 × Nat)) : List (Fin 11 × Nat) :=
  marks.map (fun (i,w) => (p.f i,w))

def mapLosses (p : PointRelabel 11) (losses : List (List (Fin 11))) : List (List (Fin 11)) :=
  losses.map (fun support => support.map p.f)

theorem clippedDemand_relabel (p : PointRelabel 11)
    (marks : List (Fin 11 × Nat)) (losses : List (List (Fin 11))) (s : FourSet 11) :
    clippedDemand (mapMarks p marks) (mapLosses p losses) s =
      clippedDemand marks losses (pull p s) := by
  simp only [clippedDemand,mapMarks,mapLosses,List.map_map,List.countP_map,List.all_map,
    Function.comp_def,pull]
  rfl

/-- A relabeling witnesses the transport from a canonical case to an
    arbitrary original case. Its existence must be established separately
    by orbit classification. -/
theorem no_relabelled_cover (c : CanonicalCase) (p : PointRelabel 11)
    (proof : List Step) (hr : checkProof c.cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = c.b)
    (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11,
      clippedDemand (mapMarks p c.marks) (mapLosses p c.losses) s ≤ incidence fs s) :
    False := by
  apply no_canonical_cover c proof hr (canonicalPalette p fs)
  · simpa [canonicalPalette] using hlen
  · exact canonicalPalette_intersecting p fs hc
  · intro s
    have h := hd (pull p.symm s)
    rw [clippedDemand_relabel, pull_inverse] at h
    simpa [CanonicalCase.dem,canonicalPalette_incidence] using h

#print axioms relabel_finRange
#print axioms pull_inverse
#print axioms disjoint_pull_iff
#print axioms clippedDemand_relabel
#print axioms no_relabelled_cover
end StahlCNFMore
