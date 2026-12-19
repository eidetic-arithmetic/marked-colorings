/-
Simultaneously bound the spare symbols and the fold. This gives
a finite generating region, including on bipartite graphs.
-/
import FracDenom.ExcessCancel

open Finset SimpleGraph
namespace FracDenom.Excess
open Tables Tables.Across

variable {V M Ω : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V} {a : M → V} {x : Record M}
    {i j : V} {r d k t : ℕ} {F : Fold G Ω k} {S : Finset Ω}

omit [Fintype V] [DecidableEq V] [DecidableEq M] [Fintype Ω] in
theorem part_data (a : M → V) (h : F.Part S t) (w : Word M) :
    data (h.toFold.colors ∘ a) w =
      (S.filter fun o => membership (F.colors ∘ a) o = w).card := by
  have he (o : S) : membership (h.toFold.colors ∘ a) o =
      membership (F.colors ∘ a) o.val := by
    funext i
    simp [membership,Fold.Part.toFold]
  unfold data hist
  simp_rw [he]
  rw [show (univ.filter (fun o : S => membership (F.colors ∘ a) o.val = w)) =
     (S.filter fun o => membership (F.colors ∘ a) o = w).subtype (· ∈ S) by ext; simp]
  rw [card_subtype]
  congr 1
  ext
  simp
  tauto

omit [Fintype V] [DecidableEq V] [DecidableEq M] in
theorem part_split (a : M → V) (h : F.Part S t) :
    data (h.toFold.colors ∘ a) +
      data (((F.whole.sdiff h (subset_univ _)).toFold).colors ∘ a) = data (F.colors ∘ a) := by
  funext w
  rw [Pi.add_apply,part_data a h,part_data]
  let P (o) := membership (F.colors ∘ a) o = w
  have hd : Disjoint (S.filter P) ((univ \ S).filter P) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
  rw [← card_union_of_disjoint hd]
  unfold data hist
  congr 1
  ext
  simp [P]
  tauto

theorem reduce_fold (hg : G.Connected) (he : G.Adj i j)
    (hx : x ∈ laws G a) (hd : Across.size x = 2*x.1+d) (hk : limit (Fintype.card V) (Fintype.card M)*d < x.1) :
    ∃ u v : Record M, u+v = x ∧ u ∈ laws G a ∧ v ∈ laws G a ∧
      u.1 = 1 ∧ Across.size u = 2 ∧ v.1 = x.1-1 ∧ Across.size v = 2*v.1+d := by
  obtain ⟨W,_,_,F,hy,hz⟩ := Across.mem.mp hx
  obtain ⟨Y,hY,S,hs,h⟩ := has_pair F hg (hy.trans hd) a he hk
  have hz' : Tables.observe a Y.mult = x.2 := (Tables.same hY).trans hz
  let T : Finset W := univ \ S
  have e : Y.Part T (x.1-1) := Y.whole.sdiff h (subset_univ _)
  let u : Record M := (1,data (h.toFold.colors ∘ a))
  let v : Record M := (x.1-1,data (e.toFold.colors ∘ a))
  have hu : u ∈ laws G a := (Across.named _).mpr ⟨h.toFold,fun _ => rfl⟩
  have hv : v ∈ laws G a := (Across.named _).mpr ⟨e.toFold,fun _ => rfl⟩
  refine ⟨u,v,Prod.ext ?_ ?_,hu,hv,rfl,?_,rfl,?_⟩
  · change 1+(x.1-1)=x.1
    omega
  · rw [data_of_fold] at hz'
    exact (part_split a h).trans hz'
  · exact (data_total _).trans ((Fintype.card_coe _).trans hs)
  rw [show Across.size v = T.card from (data_total _).trans (Fintype.card_coe _)]
  change (univ \ S).card = 2*(x.1-1)+d
  rw [card_sdiff_of_subset (subset_univ _),hs,card_univ]
  omega

def Short (N L : ℕ) (x : Record M) :=
  ∃ d ≤ L, Across.size x = 2*x.1+d ∧ (x.1 ≤ N*d ∨ x.1 = 1 ∧ d = 0)

variable [Fintype G.edgeSet]

theorem finite_test (hg : G.Connected) (he : G.Adj i j)
    (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r) (D : AddSubmonoid (Record M)) :
    laws G a ≤ D ↔ ∀ x ∈ laws G a,
      Short (limit (Fintype.card V) (Fintype.card M)) (bound r (Fintype.card M)) x → x ∈ D := by
  refine ⟨fun h _ hx _ => h hx,fun ht => (test_all hg hr _).mpr ?_⟩
  intro x hx hb
  have hl := Two.edge_lower he (fold_of_record hx)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
  have hm : d ≤ bound r (Fintype.card M) := by omega
  clear hl hb
  generalize hk : x.1 = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases h : x.1 ≤ limit (Fintype.card V) (Fintype.card M)*d
    · exact ht _ hx ⟨d,hm,hd,.inl h⟩
    obtain ⟨u,v,hx',hu,hv,hu',hs,hv',hs'⟩ := reduce_fold hg he hx hd (by omega)
    rw [← hx']
    exact D.add_mem (ht _ hu ⟨0,by omega,by omega,.inr ⟨hu',rfl⟩⟩)
      (ih _ (show v.1 < k by omega) v hv hs' rfl)

theorem finite_generators (hg : G.Connected) (he : G.Adj i j)
    (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r) (a : M → V) :
    AddSubmonoid.closure {x ∈ laws G a |
      Short (limit (Fintype.card V) (Fintype.card M)) (bound r (Fintype.card M)) x} = laws G a := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ h => h.1) ?_
  exact (finite_test hg he hr _).mpr fun _ hx hb => AddSubmonoid.subset_closure ⟨hx,hb⟩

theorem finite_region (M : Type) [Fintype M] [DecidableEq M] (N L : ℕ) :
    {x : Record M | Short N L x}.Finite := by
  let k := N*L + 1
  let m : Record M := (k,fun _ => 2*k+L)
  refine (Set.finite_Iic m).subset ?_
  rintro x ⟨d,hd,he,h⟩
  have hk : x.1 ≤ k := by
    have := Nat.mul_le_mul_left N hd
    unfold k; omega
  refine ⟨hk,fun w => ?_⟩
  have hx : x.2 w ≤ Across.size x := single_le_sum (f := x.2) (by intros; omega) (mem_univ w)
  change x.2 w ≤ 2*k+L
  omega

end FracDenom.Excess
