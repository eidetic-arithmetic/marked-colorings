/-
Grow the drawing and its decomposition by a single four-vertex
bag, preserving the existing bags and the unused triangular regions.
-/
import FracDenom.BalanceBoard

noncomputable section
open Finset
namespace FracDenom.Balance
open PlanarEmbed
open Seam (Bags)

variable {x y z p q r s w : Point} {B C : Board} {f : Face x y z}

def Radial (x y z p q : Point) :=
  (p = center x y z ∧ (corner x y z q ∨ q = center x y z)) ∨
  (q = center x y z ∧ corner x y z p)

theorem Radial.endpt (h : Radial x y z p q) : p = center x y z ∨ q = center x y z :=
  h.imp And.left And.left

theorem Radial.line (h : Radial x y z p q) (f : Face x y z) (hw : w ∈ ClosedSeg p q) :
    (w = p ∨ w = q ∨ f.inner w) ∧ ¬ f.one.inner w ∧ ¬ f.two.inner w ∧ ¬ f.three.inner w := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨Or.inr (f.ray h (reverse_seg hw)),f.ray_misses h (reverse_seg hw)⟩
  exact ⟨(f.ray (.inl h) hw).imp_right Or.inr,f.ray_misses (.inl h) hw⟩

theorem Radial.apart (h : Radial x y z p q) (ho : Open B f) (g : B.D.Holds r s)
    (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) :
    Disjoint (ClosedSeg p q) (ClosedSeg r s) := by
  have excl (a) (ha : corner x y z a ∨ a = center x y z) (ar : a ≠ r) (as' : a ≠ s)
      (e : a ∈ ClosedSeg r s) : False := by
    rcases ha with ha|rfl
    · exact Set.disjoint_left.mp (B.flat (ho.holds ha ha) g ar as' ar as')
        (show a ∈ ClosedSeg a a from ⟨0,le_rfl,by norm_num,by simp [segPoint]⟩) e
    exact ho.clear ⟨_,_,g,e⟩ f.center_in
  apply Set.disjoint_left.mpr
  intro w hw hw'
  rcases (h.line f hw).1 with rfl|rfl|hi
  · apply excl _ _ pr ps hw'
    exact h.elim (fun t => Or.inr t.1) (fun t => Or.inl t.2)
  · apply excl _ _ qr qs hw'
    exact h.elim (fun t => t.2) (fun t => Or.inr t.1)
  exact ho.clear ⟨_,_,g,hw'⟩ hi

def Fans (B : Board) (D : Bags Point 3) (x y z : Point) :=
  ∀ ⦃p q⦄, D.Holds p q → B.D.Holds p q ∨ Radial x y z p q

theorem clean_grow {D : Bags Point 3} (ho : Open B f) (hf : Fans B D x y z) : Clean D := by
  intro p q r s h g pr ps qr qs
  rcases hf h with a|a <;> rcases hf g with b|b
  · exact B.flat a b pr ps qr qs
  · exact (b.apart ho a pr.symm qr.symm ps.symm qs.symm).symm
  · exact a.apart ho b pr ps qr qs
  rcases a.endpt with rfl|rfl <;> rcases b.endpt with rfl|rfl <;> contradiction

theorem robust_grow {D : Bags Point 3} (ho : Open B f) (keep : B.D.Keeps D)
    (hf : Fans B D x y z) (h : ∃ i, x ∈ D.bag i ∧ y ∈ D.bag i ∧ center x y z ∈ D.bag i) :
    Robust D := by
  intro a P step
  obtain ⟨i,hx,hy,hm⟩ := h
  obtain ⟨v,hv,g,hv'⟩ : ∃ v, v ≠ a ∧ B.D.Holds v v ∧ D.Holds (center x y z) v := by
    by_cases e : x = a
    · exact ⟨y,(show y ≠ a by exact fun h => f.ne (e.trans h.symm)),(B.mem y).mp ho.mid,_,hm,hy⟩
    exact ⟨x,e,(B.mem x).mp ho.left,_,hm,hx⟩
  have aux (p) (hp : p ≠ a) (h : D.Holds p p) : P p ↔ P v := by
    rcases hf h with g'|g'
    · exact B.strong a P (fun i j hi hj ij => step i j hi hj (keep ij)) p v hp hv g' g
    have e := g'.endpt.elim id id
    subst p
    exact step _ _ hp hv hv'
  exact fun p q hp hq h g => (aux p hp h).trans (aux q hq g).symm

structure Added (B C : Board) (f : Face x y z) : Prop where
  inc : B.Inc C
  eq : C.pts = insert (center x y z) B.pts
  fans : Fans B C.D x y z
  inside : Inside f B C
  one : Open C f.one
  two : Open C f.two
  three : Open C f.three

theorem Open.add (ho : Open B f) : ∃ C, Added B C f := by
  let w := center x y z
  let S : Finset Point := {w,x,y,z}
  have hc : S.card ≤ 3+1 := by
    have h₁ := card_insert_le w ({x,y,z} : Finset Point)
    have h₂ := card_insert_le x ({y,z} : Finset Point)
    have h₃ := card_insert_le y ({z} : Finset Point)
    rw [card_singleton] at h₃
    unfold S; omega
  obtain ⟨i,hx,hy,hz⟩ := ho.bag
  have hS (p) : p ∈ S ↔ p = w ∨ corner x y z p := by simp [S,corner]
  obtain ⟨D,keep,⟨j,hj⟩,old,new⟩ := B.D.grow i S hc (by
    intro p hp l hl
    rcases (hS _).mp hp with rfl|rfl|rfl|rfl
    · exact (ho.fresh ((B.mem _).mpr ⟨l,hl,hl⟩)).elim
    · exact hx
    · exact hy
    exact hz)
  have hf : Fans B D x y z := by
    rintro p q ⟨l,hp,hq⟩
    rcases new l with e|⟨k,e⟩
    · rw [e,hS] at hp hq
      rcases hp with hp|hp
      · exact .inr (.inl ⟨hp,hq.symm⟩)
      rcases hq with hq|hq
      · exact .inr (.inr ⟨hq,hp⟩)
      exact .inl (ho.holds hp hq)
    exact .inl ⟨k,e ▸ hp,e ▸ hq⟩
  have hx' : x ∈ D.bag j := by simp [hj,S]
  have hy' : y ∈ D.bag j := by simp [hj,S]
  have hz' : z ∈ D.bag j := by simp [hj,S]
  have hw' : center x y z ∈ D.bag j := by simp [hj,S,w]
  have hm (p) : p ∈ insert w B.pts ↔ D.Holds p p := by
    rw [mem_insert,B.mem]
    constructor
    · rintro (rfl|g)
      · exact ⟨j,hw',hw'⟩
      exact keep g
    intro h
    exact (hf h).elim Or.inr (fun t => Or.inl (t.endpt.elim id id))
  let C : Board := ⟨D,_,hm,clean_grow ho hf,robust_grow ho keep hf ⟨_,hx',hy',hw'⟩⟩
  have hi {p} (h : C.touches p) : B.touches p ∨ f.inner p ∧
      ¬ f.one.inner p ∧ ¬ f.two.inner p ∧ ¬ f.three.inner p := by
    obtain ⟨r,s,g,hp⟩ := h
    rcases hf g with e|e
    · exact .inl ⟨_,_,e,hp⟩
    have eh (p) (h : p ∈ C.pts) : B.touches p ∨ f.inner p := by
      change p ∈ insert w B.pts at h
      rcases mem_insert.mp h with rfl|h
      · exact .inr f.center_in
      exact .inl (Board.in_trace h)
    have out : B.touches p ∨ f.inner p := by
      rcases (e.line f hp).1 with rfl|rfl|hh
      · obtain ⟨l,h,hy⟩ := g
        exact eh _ ((C.mem _).mpr ⟨l,h,h⟩)
      · obtain ⟨l,h,hy⟩ := g
        exact eh _ ((C.mem _).mpr ⟨l,hy,hy⟩)
      exact .inr hh
    exact out.imp_right fun t => ⟨t,(e.line f hp).2⟩
  refine ⟨C,old,rfl,hf,fun _ h => (hi h).imp_right And.left,
    ⟨⟨j,hx',hy',hw'⟩,?_⟩,⟨⟨j,hx',hz',hw'⟩,?_⟩,⟨⟨j,hy',hz',hw'⟩,?_⟩⟩
  · exact fun _ h g => (hi h).elim (fun e => ho.clear e (f.child_inner g))
      (fun e => e.2.1 g)
  · exact fun _ h g => (hi h).elim (fun e => ho.clear e (f.turn_inner.mp (f.turn.child_inner g)))
      (fun e => e.2.2.1 g)
  exact fun _ h g => (hi h).elim (fun e => ho.clear e
      (f.swap_inner.mp (f.swap.turn_inner.mp (f.swap.turn.child_inner g))))
    (fun e => e.2.2.2 g)

end FracDenom.Balance
