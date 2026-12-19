/- Degree-four realization by chains of overlapping triangles.
   The port numbering is a bijection with the old incidences. -/
import FracDenom.CliqueSync
import FracDenom.ColoringTransport
import FracDenom.Split

open Finset SimpleGraph
namespace FracDenom.PortChain

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)
noncomputable section
local instance (v : V) : Fintype {w // G.Adj v w} := Fintype.ofFinite _
def slots (v : V) : ℕ := Fintype.card {w // G.Adj v w}
def port (v : V) : {w // G.Adj v w} ≃ Fin (slots G v) := Fintype.equivFin _
abbrev Vertex := Σ v : V, Fin (slots G v + 1) ⊕ (Fin (slots G v) × Fin 3)
def root (v : V) (j : Fin (slots G v + 1)) : Vertex G := ⟨v, Sum.inl j⟩
def cell (v : V) (i : Fin (slots G v)) (a : Fin 3) : Vertex G := ⟨v, Sum.inr (i,a)⟩
def terminal (v : V) (i : Fin (slots G v)) := cell G v i 0
def core (v : V) (i : Fin (slots G v)) : Finset (Vertex G) := {cell G v i 1, cell G v i 2}

omit [DecidableEq V] in
@[simp] lemma root_ne_cell (v w : V) (i : Fin (slots G v + 1))
    (j : Fin (slots G w)) (a : Fin 3) : root G v i ≠ cell G w j a := by
  intro h
  have hv := congrArg Sigma.fst h
  change v = w at hv
  subst w
  simp [root, cell] at h

omit [DecidableEq V] in
@[simp] lemma root_eq_root (v : V) (i j : Fin (slots G v + 1)) :
    root G v i = root G v j ↔ i = j := by simp [root]
omit [DecidableEq V] in
@[simp] lemma cell_eq_cell (v : V) (i j : Fin (slots G v)) (a b : Fin 3) :
    cell G v i a = cell G v j b ↔ i = j ∧ a = b := by simp [cell]

/-- The reverse incidence. In particular every terminal has just one outside neighbor. -/
def partner (v : V) (i : Fin (slots G v)) : Vertex G :=
  let w := (port G v).symm i
  terminal G w.val (port G w.val ⟨v, w.property.symm⟩)

omit [DecidableEq V] in
theorem partner_port {v w : V} (h : G.Adj v w) :
    partner G v (port G v ⟨w,h⟩) = terminal G w (port G w ⟨v,h.symm⟩) := by
  change (fun z : {w // G.Adj v w} =>
    terminal G z.val (port G z.val ⟨v,z.property.symm⟩))
      ((port G v).symm (port G v ⟨w,h⟩)) = _
  rw [Equiv.symm_apply_apply]

/-- Oriented local edges, plus the old edges between ports. -/
def Rel (x y : Vertex G) : Prop :=
  (∃ (v : V) (i : Fin (slots G v)) (a : Fin 3),
    a ≠ 0 ∧ (x = root G v i.castSucc ∨ x = root G v i.succ) ∧ y = cell G v i a) ∨
  (∃ (v : V) (i : Fin (slots G v)) (a b : Fin 3),
    a ≠ b ∧ x = cell G v i a ∧ y = cell G v i b) ∨
  (∃ (v w : V) (h : G.Adj v w),
    x = terminal G v (port G v ⟨w,h⟩) ∧ y = terminal G w (port G w ⟨v,h.symm⟩))

def graph : SimpleGraph (Vertex G) := SimpleGraph.fromRel (Rel G)

omit [DecidableEq V] in
lemma root_adj_cell (v : V) (i : Fin (slots G v)) (a : Fin 3) (ha : a ≠ 0)
    (j : Fin (slots G v + 1)) (hj : j = i.castSucc ∨ j = i.succ) :
    (graph G).Adj (root G v j) (cell G v i a) := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  exact ⟨root_ne_cell G v v j i a, Or.inl (Or.inl ⟨v,i,a,ha,hj.imp (congrArg (root G v)) (congrArg (root G v)),rfl⟩)⟩

omit [DecidableEq V] in
lemma cell_adj_cell (v : V) (i : Fin (slots G v)) (a b : Fin 3) (hab : a ≠ b) :
    (graph G).Adj (cell G v i a) (cell G v i b) := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  exact ⟨by simpa using hab, Or.inl (Or.inr (Or.inl ⟨v,i,a,b,hab,rfl,rfl⟩))⟩

omit [DecidableEq V] in
lemma terminal_adj {v w : V} (h : G.Adj v w) :
    (graph G).Adj (terminal G v (port G v ⟨w,h⟩))
        (terminal G w (port G w ⟨v,h.symm⟩)) := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  refine ⟨fun he => G.ne_of_adj h (congrArg Sigma.fst he), Or.inl (Or.inr (Or.inr ⟨v,w,h,rfl,rfl⟩))⟩

lemma core_card (v : V) (i : Fin (slots G v)) : (core G v i).card = 2 := by
  simp [core, show (1 : Fin 3) ≠ 2 by decide]

lemma clique_insert_core (v : V) (i : Fin (slots G v)) (x : Vertex G)
    (hx : x ∉ core G v i)
    (h1 : (graph G).Adj x (cell G v i 1))
    (h2 : (graph G).Adj x (cell G v i 2)) :
    (graph G).IsClique (↑(insert x (core G v i)) : Set (Vertex G)) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_insert, core, Finset.mem_singleton] at ha hb
  have h12 := cell_adj_cell G v i 1 2 (by decide)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first | exact (hab rfl).elim | exact h1 | exact h2 | exact h1.symm | exact h2.symm | exact h12 | exact h12.symm

theorem sync (f : FracColoring (graph G)) (hf : f.weight = 3)
    {I : Finset (Vertex G)} (hI : f.w I ≠ 0) (v : V) :
    (∀ j, root G v j ∈ I ↔ root G v 0 ∈ I) ∧
      ∀ i, terminal G v i ∈ I ↔ root G v 0 ∈ I := by
  apply chain_sync f (root G v) (terminal G v) (core G v) hf hI (core_card G v)
  · intro i
    have hn : root G v i.castSucc ∉ core G v i := by simp [core]
    exact ⟨hn, clique_insert_core G v i _ hn
      (root_adj_cell G v i 1 (by decide) _ (Or.inl rfl))
      (root_adj_cell G v i 2 (by decide) _ (Or.inl rfl))⟩
  · intro i
    have hn : root G v i.succ ∉ core G v i := by simp [core]
    exact ⟨hn, clique_insert_core G v i _ hn
      (root_adj_cell G v i 1 (by decide) _ (Or.inr rfl))
      (root_adj_cell G v i 2 (by decide) _ (Or.inr rfl))⟩
  · intro i
    have hn : terminal G v i ∉ core G v i := by simp [terminal, core, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]
    exact ⟨hn, clique_insert_core G v i _ hn
      (cell_adj_cell G v i 0 1 (by decide))
      (cell_adj_cell G v i 0 2 (by decide))⟩

def mark (v : V) : Finset (Vertex G) := {root G v 0, root G v (Fin.last (slots G v))}
def project (I : Finset (Vertex G)) : Finset V :=
  ColoringTransport.preSet (fun v => root G v 0) I

theorem project_indep (f : FracColoring (graph G)) (hf : f.weight = 3)
    (I : Finset (Vertex G)) (hI : f.w I ≠ 0) :
    G.IsIndepSet (project G I : Set V) := by
  have hind : (graph G).IsIndepSet (I : Set (Vertex G)) := by
    by_contra h; exact hI (f.indep I h)
  intro v hv w hw _ h
  change v ∈ project G I at hv
  change w ∈ project G I at hw
  have hv' := (ColoringTransport.mem_preSet (fun v => root G v 0) I v).1 hv
  have hw' := (ColoringTransport.mem_preSet (fun v => root G v 0) I w).1 hw
  have a := (sync G f hf hI v).2 (port G v ⟨w,h⟩)
  have b := (sync G f hf hI w).2 (port G w ⟨v,h.symm⟩)
  exact hind (a.2 hv') (b.2 hw') (terminal_adj G h).ne (terminal_adj G h)

def projectFrac (f : FracColoring (graph G)) (hf : f.weight = 3) : FracColoring G :=
  ColoringTransport.frac f (project G) (fun v => root G v 0) (project_indep G f hf)
    (fun I _ x => ColoringTransport.mem_preSet _ I x)

theorem projectFrac_weight (f : FracColoring (graph G)) (hf : f.weight = 3) :
    (projectFrac G f hf).weight = 3 :=
  (ColoringTransport.frac_weight _ _ _ _ _).trans hf

lemma meets_mark (f : FracColoring (graph G)) (hf : f.weight = 3)
    {I : Finset (Vertex G)} (hI : f.w I ≠ 0) (v : V) :
    (I ∩ mark G v).Nonempty ↔ v ∈ project G I := by
  simp only [project, ColoringTransport.mem_preSet, Finset.Nonempty, Finset.mem_inter,
    mark, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact ha
    · exact (sync G f hf hI v).1 _ |>.1 ha
  · intro h
    exact ⟨_, h, Or.inl rfl⟩

theorem projectFrac_event (f : FracColoring (graph G)) (hf : f.weight = 3) (v w : V) :
    eventMass (projectFrac G f hf).w {v} {w} = eventMass f.w (mark G v) (mark G w) := by
  apply ColoringTransport.event_push
  intro I hI
  unfold MeetsBoth
  rw [meets_mark G f hf hI v, meets_mark G f hf hI w]
  simp [Finset.Nonempty]

/-- Projection at positive integral scale uses the same supported sets. -/
def projectInt {s : ℕ} (hs : 1 ≤ s) (f : IntColoring (graph G) 3 s) : IntColoring G 3 s :=
  ColoringTransport.int f (project G) (fun v => root G v 0)
    (fun I hI => project_indep G (IntColoring.toFrac hs f)
      (by exact_mod_cast IntColoring.toFrac_weight hs f) I (by
        have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
        exact div_ne_zero (by exact_mod_cast hI) hsR))
    (fun I _ x => ColoringTransport.mem_preSet _ I x)

theorem projectInt_event {s : ℕ} (hs : 1 ≤ s) (f : IntColoring (graph G) 3 s) (v w : V) :
    intEvent (projectInt G hs f).w {v} {w} = intEvent f.w (mark G v) (mark G w) := by
  apply ColoringTransport.intEvent_push
  intro I hI
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hn : (IntColoring.toFrac hs f).w I ≠ 0 :=
    div_ne_zero (by exact_mod_cast hI) hsR
  have hf : (IntColoring.toFrac hs f).weight = 3 := by exact_mod_cast IntColoring.toFrac_weight hs f
  unfold MeetsBoth
  rw [meets_mark G _ hf hn v, meets_mark G _ hf hn w]
  simp [Finset.Nonempty]

/-- The steps incident to a root: at most one on either side. -/
def rootSteps (v : V) (j : Fin (slots G v + 1)) : Finset (Fin (slots G v)) :=
  univ.filter fun i => j = i.castSucc ∨ j = i.succ

omit [DecidableEq V] in
lemma rootSteps_card (v : V) (j : Fin (slots G v + 1)) :
    (rootSteps G v j).card ≤ 2 := by
  classical
  let L := (univ : Finset (Fin (slots G v))).filter fun i => j = i.castSucc
  let R := (univ : Finset (Fin (slots G v))).filter fun i => j = i.succ
  have hL : L.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    exact Fin.ext (by simpa using congrArg Fin.val (ha'.symm.trans hb'))
  have hR : R.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    have he := congrArg Fin.val (ha'.symm.trans hb')
    apply Fin.ext; simp at he; omega
  have he : rootSteps G v j = L ∪ R := by ext a; simp [rootSteps,L,R]
  rw [he]
  exact (Finset.card_union_le L R).trans (by omega)

omit [DecidableEq V] in
lemma rootSteps_card_endpoint (v : V) (j : Fin (slots G v + 1))
    (hj : j = 0 ∨ j = Fin.last (slots G v)) : (rootSteps G v j).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [rootSteps, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  apply Fin.ext
  rcases hj with rfl | rfl <;> rcases ha with ha | ha <;> rcases hb with hb | hb
  all_goals have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb
  all_goals simp at h1 h2
  all_goals omega

def rootNbr (v : V) (j : Fin (slots G v + 1)) : Finset (Vertex G) :=
  (rootSteps G v j).biUnion (core G v)

lemma rootNbr_card (v : V) (j : Fin (slots G v + 1)) :
    (rootNbr G v j).card ≤ 2 * (rootSteps G v j).card := by
  unfold rootNbr
  refine Finset.card_biUnion_le.trans ?_
  simp [core_card, Nat.mul_comm]

lemma root_rel (v : V) (j : Fin (slots G v + 1)) {y : Vertex G}
    (h : Rel G (root G v j) y) : y ∈ rootNbr G v j := by
  rcases h with ⟨w,i,a,ha,hx,rfl⟩ | ⟨w,i,a,b,hab,hx,hy⟩ | ⟨u,w,huw,hx,hy⟩
  · have hv : v = w := by rcases hx with h | h <;> exact congrArg Sigma.fst h
    subst w
    have hj : j = i.castSucc ∨ j = i.succ := hx.imp (root_eq_root G v ..).1 (root_eq_root G v ..).1
    have hai : a = 1 ∨ a = 2 := by fin_cases a <;> simp_all
    apply Finset.mem_biUnion.2
    exact ⟨i, by simp [rootSteps,hj], by rcases hai with rfl | rfl <;> simp [core]⟩
  · exact (root_ne_cell G _ _ _ _ _ hx).elim
  · exact (root_ne_cell G _ _ _ _ _ hx).elim

omit [DecidableEq V] in
lemma not_rel_root (v : V) (j : Fin (slots G v + 1)) (y : Vertex G) :
    ¬ Rel G y (root G v j) := by
  rintro (⟨w,i,a,ha,hx,hy⟩ | ⟨w,i,a,b,hab,hx,hy⟩ | ⟨u,w,huw,hx,hy⟩)
  all_goals exact root_ne_cell G _ _ _ _ _ hy

lemma root_deg (v : V) (j : Fin (slots G v + 1)) :
    ((graph G).neighborSet (root G v j)).ncard ≤ 2 * (rootSteps G v j).card := by
  refine (ncard_le_finset (S := rootNbr G v j) ?_).trans (rootNbr_card G v j)
  intro y hy
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 hy).2 with h | h
  · exact root_rel G v j h
  · exact (not_rel_root G v j y h).elim

/-- The two remaining entries in the cell and either the two roots or the reverse port. -/
def cellNbr (v : V) (i : Fin (slots G v)) (a : Fin 3) : Finset (Vertex G) :=
  ((univ.erase a).image (cell G v i)) ∪
    if a = 0 then {partner G v i} else {root G v i.castSucc, root G v i.succ}

lemma cellNbr_card (v : V) (i : Fin (slots G v)) (a : Fin 3) :
    (cellNbr G v i a).card ≤ 4 := by
  classical
  unfold cellNbr
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (univ.erase a)) (f := cell G v i)
  have h2 : ((univ : Finset (Fin 3)).erase a).card = 2 := by simp
  have h3 : (if a = 0 then {partner G v i} else {root G v i.castSucc, root G v i.succ} : Finset (Vertex G)).card ≤ 2 := by
    split_ifs
    · simp
    · exact Finset.card_insert_le _ _ |>.trans (by simp)
  omega

lemma cell_rel (v : V) (i : Fin (slots G v)) (a : Fin 3) {y : Vertex G}
    (h : Rel G (cell G v i a) y) : y ∈ cellNbr G v i a := by
  rcases h with ⟨w,j,b,hb,hx,hy⟩ | ⟨w,j,b,c,hbc,hx,rfl⟩ | ⟨u,w,huw,hx,rfl⟩
  · rcases hx with hx | hx <;> exact (root_ne_cell G _ _ _ _ _ hx.symm).elim
  · have hv : v = w := congrArg Sigma.fst hx
    subst w
    obtain ⟨rfl,rfl⟩ := (cell_eq_cell G v ..).1 hx
    apply Finset.mem_union_left
    apply Finset.mem_image.2
    exact ⟨c, by simp [hbc.symm],rfl⟩
  · have hv : v = u := congrArg Sigma.fst hx
    subst u
    obtain ⟨rfl,rfl⟩ := (cell_eq_cell G v ..).1 hx
    simp [cellNbr, partner_port]

lemma rel_cell (v : V) (i : Fin (slots G v)) (a : Fin 3) {y : Vertex G}
    (h : Rel G y (cell G v i a)) : y ∈ cellNbr G v i a := by
  rcases h with ⟨w,j,b,hb,hx,hy⟩ | ⟨w,j,b,c,hbc,hx,hy⟩ | ⟨u,w,huw,hx,hy⟩
  · have hv : v = w := congrArg Sigma.fst hy
    subst w
    obtain ⟨rfl,rfl⟩ := (cell_eq_cell G v ..).1 hy
    rcases hx with rfl | rfl <;> simp [cellNbr,hb]
  · exact cell_rel G v i a (Or.inr (Or.inl ⟨w,j,c,b,hbc.symm,hy,hx⟩))
  · exact cell_rel G v i a (Or.inr (Or.inr ⟨w,u,huw.symm,hy,hx⟩))

theorem degree : DegLE (graph G) 4 := by
  rintro ⟨v, j | ⟨i,a⟩⟩
  · exact (root_deg G v j).trans (by have := rootSteps_card G v j; omega)
  · refine (ncard_le_finset (S := cellNbr G v i a) ?_).trans (cellNbr_card G v i a)
    intro y hy
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hy).2 with h | h
    · exact cell_rel G v i a h
    · exact rel_cell G v i a h

theorem mark_degree (v : V) (x : Vertex G) (hx : x ∈ mark G v) :
    ((graph G).neighborSet x).ncard ≤ 2 := by
  simp only [mark, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (root_deg G v 0).trans (by have := rootSteps_card_endpoint G v 0 (Or.inl rfl); omega)
  · exact (root_deg G v _).trans (by have := rootSteps_card_endpoint G v (Fin.last _) (Or.inr rfl); omega)

theorem mark_disjoint {v w : V} (h : v ≠ w) : Disjoint (mark G v) (mark G w) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [mark, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with he | he <;> exact h (congrArg Sigma.fst he)

theorem mark_card_le (v : V) : (mark G v).card ≤ 2 := by
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem degree_join {v w : V} (h : v ≠ w) : DegLE (joinAB (graph G) (mark G v) (mark G w)) 4 := by
  classical
  intro x
  let A := mark G v
  let B := mark G w
  have hd : Disjoint A B := mark_disjoint G h
  have hsub : (joinAB (graph G) A B).neighborSet x ⊆
      (graph G).neighborSet x ∪ ↑(if x ∈ A then B else ∅) ∪ ↑(if x ∈ B then A else ∅) := by
    intro y hy
    simp only [SimpleGraph.mem_neighborSet, joinAB_adj] at hy
    rcases hy with hy | ⟨-, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact Or.inl (Or.inl hy)
    · exact Or.inl (Or.inr (by simp [hx,hy]))
    · exact Or.inr (by simp [hx,hy])
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  have u1 := Set.ncard_union_le ((graph G).neighborSet x ∪ ↑(if x ∈ A then B else ∅))
    (↑(if x ∈ B then A else ∅) : Set (Vertex G))
  have u2 := Set.ncard_union_le ((graph G).neighborSet x) (↑(if x ∈ A then B else ∅) : Set (Vertex G))
  rw [Set.ncard_coe_finset] at u1 u2
  have ha : A.card ≤ 2 := mark_card_le G v
  have hb : B.card ≤ 2 := mark_card_le G w
  by_cases hA : x ∈ A
  · have hB : x ∉ B := Finset.disjoint_left.1 hd hA
    have hdeg := mark_degree G v x hA
    simp only [hA,hB,ite_true,ite_false,Finset.card_empty] at u1 u2 ⊢
    omega
  · by_cases hB : x ∈ B
    · have hdeg := mark_degree G w x hB
      simp only [hA,hB,ite_true,ite_false,Finset.card_empty] at u1 u2 ⊢
      omega
    · have hdeg := degree G x
      simp only [hA,hB,ite_false,Finset.card_empty] at u1 u2 ⊢
      omega

/- A specified triangle through each original vertex gives a homomorphism back. -/
variable (tri : V → Fin 3 → V) (hzero : ∀ v, tri v 0 = v)
  (htri : ∀ v a b, a ≠ b → G.Adj (tri v a) (tri v b))

def read : Vertex G → V
  | ⟨v, Sum.inl _⟩ => v
  | ⟨v, Sum.inr (_,a)⟩ => tri v a

omit [DecidableEq V] in
@[simp] lemma read_root (v : V) (i : Fin (slots G v + 1)) : read G tri (root G v i) = v := rfl
omit [DecidableEq V] in
@[simp] lemma read_cell (v : V) (i : Fin (slots G v)) (a : Fin 3) : read G tri (cell G v i a) = tri v a := rfl

include hzero htri in
omit [DecidableEq V] in
theorem read_adj {x y : Vertex G} (h : (graph G).Adj x y) : G.Adj (read G tri x) (read G tri y) := by
  have go : ∀ {a b}, Rel G a b → G.Adj (read G tri a) (read G tri b) := by
    intro a b hh
    rcases hh with ⟨v,i,c,hc,ha,rfl⟩ | ⟨v,i,c,d,hcd,rfl,rfl⟩ | ⟨v,w,hvw,rfl,rfl⟩
    · rcases ha with rfl | rfl <;> simpa only [read_root, read_cell, hzero] using htri v 0 c hc.symm
    · exact htri v c d hcd
    · simpa only [terminal, read_cell, hzero] using hvw
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
  · exact go h
  · exact (go h).symm

include hzero htri in
def liftFrac (f : FracColoring G) : FracColoring (graph G) :=
  ColoringTransport.pullFrac (read G tri) (read_adj G tri hzero htri) f

include hzero htri in
def liftInt {b s : ℕ} (f : IntColoring G b s) : IntColoring (graph G) b s :=
  ColoringTransport.pullInt (read G tri) (read_adj G tri hzero htri) f

include hzero htri in
theorem liftFrac_weight (f : FracColoring G) : (liftFrac G tri hzero htri f).weight = f.weight :=
  ColoringTransport.pullFrac_weight _ _ _

lemma lift_mark (I : Finset V) (v : V) :
    (ColoringTransport.preSet (read G tri) I ∩ mark G v).Nonempty ↔ v ∈ I := by
  simp only [Finset.Nonempty, Finset.mem_inter, ColoringTransport.mem_preSet, mark,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl | rfl⟩ <;> exact ha
  · intro h
    exact ⟨root G v 0, h, Or.inl rfl⟩

include hzero htri in
theorem liftFrac_event (f : FracColoring G) (v w : V) :
    eventMass (liftFrac G tri hzero htri f).w (mark G v) (mark G w) = eventMass f.w {v} {w} := by
  apply ColoringTransport.event_push
  intro I _
  unfold MeetsBoth
  rw [lift_mark G tri I v, lift_mark G tri I w]
  simp [Finset.Nonempty]

include hzero htri in
theorem liftInt_event {b s : ℕ} (f : IntColoring G b s) (v w : V) :
    intEvent (liftInt G tri hzero htri f).w (mark G v) (mark G w) = intEvent f.w {v} {w} := by
  apply ColoringTransport.intEvent_push
  intro I _
  unfold MeetsBoth
  rw [lift_mark G tri I v, lift_mark G tri I w]
  simp [Finset.Nonempty]

omit [DecidableEq V] in
theorem slots_pos (v : V) (hne : ∃ w, G.Adj v w) : 0 < slots G v := by
  obtain ⟨w,hw⟩ := hne
  let : Nonempty {w // G.Adj v w} := ⟨⟨w,hw⟩⟩
  exact Fintype.card_pos

theorem mark_card (v : V) (hne : ∃ w, G.Adj v w) : (mark G v).card = 2 := by
  have hp := slots_pos G v hne
  have h : root G v 0 ≠ root G v (Fin.last (slots G v)) := by
    intro h
    have he := congrArg Fin.val ((root_eq_root G v ..).1 h)
    simp at he
    omega
  simp [mark,h]

theorem chi_ge (v : V) (hne : ∃ w, G.Adj v w) : (3 : ℝ) ≤ fracChromaticNumber (graph G) := by
  let i : Fin (slots G v) := ⟨0, slots_pos G v hne⟩
  have hn : root G v i.castSucc ∉ core G v i := by simp [core]
  have hc := clique_insert_core G v i _ hn
    (root_adj_cell G v i 1 (by decide) _ (Or.inl rfl))
    (root_adj_cell G v i 2 (by decide) _ (Or.inl rfl))
  have h := card_le_fracChromaticNumber_of_isClique hc
  rwa [Finset.card_insert_of_notMem hn, core_card] at h

include hzero htri in
theorem chi_eq (v : V) (hG : fracChromaticNumber G = 3) :
    fracChromaticNumber (graph G) = 3 := by
  have hn : ∃ w, G.Adj v w := ⟨tri v 1, by simpa only [hzero] using htri v 0 1 (by decide)⟩
  refine le_antisymm ?_ (chi_ge G v hn)
  obtain ⟨f,hf⟩ := exists_optimal G
  rw [← hG, ← hf, ← liftFrac_weight G tri hzero htri f]
  exact fracChromaticNumber_le _

omit [DecidableEq V] in
theorem card_vertices : Fintype.card (Vertex G) = Fintype.card V + 4 * ∑ v, slots G v := by
  simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  simp_rw [show ∀ n : ℕ, n + 1 + n * 3 = 1 + 4 * n by intro n; omega]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

end
end FracDenom.PortChain
