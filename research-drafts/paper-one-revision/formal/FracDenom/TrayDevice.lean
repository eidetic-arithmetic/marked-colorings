/-
Read all intersections from an arbitrary coloring at equality.
Conversely each pure table entry can be written and disjoint
unions realize all sums within the zero face of each setting.
-/
import FracDenom.TrayDisplay

open SimpleGraph
namespace FracDenom.Tray
open Branch
open Guard (Wire Word target aux main)

variable {W X V J I : Type} {d g t s a b Q M : ℕ} {L : Book X} {v : X} {K : Book W}
  {P : Panel (Wire W X) V} {B : I → Box J}

structure Makes (K : Book W) (f : J ↪ W) (U : Set (Record J)) : Prop where
  read : ∀ {s} (σ : Fin s → W → Bool), K.Good σ → (s,counts f σ) ∈ AddSubmonoid.closure U
  write : ∀ p ∈ U, ∃ σ : Fin p.1 → W → Bool, K.Good σ ∧ counts f σ = p.2

theorem device [Fintype V] [DecidableEq V] {f : J ↪ W} {U : Set (Record J)}
    (r : Guard.Rare L v Q M) (h : P.Realizes (Guard.System K L v M) d g)
    (hp : pinned P) (u : Makes K f U) : (display P f).Works (AddSubmonoid.closure U) Q d g := by
  refine ⟨fun _ => h.connected _,fun _ => h.degree _,fun _ => h.wide _,fun _ => h.lower _,
    ?_,?_,fun _ _ => h.separate _ _,h.left_injective.comp (wire_injective f),
    h.injective.comp (wire_injective f),fun A j => hp _ _,?_,?_,fun hs hu => release h r hs hu⟩
  · intro A j
    have he : closed f (insert j A) = insert (wire f j) (closed f A : Set (Wire W X)) := by
      simp only [closed,Set.image_insert_eq,Set.insert_comm]
    change P.graph _ = _
    rw [he,h.toggle]
    rfl
  · intro A j
    change (P.graph (closed f A)).Adj (P.left _) (P.right _) ↔ _
    rw [h.marked]
    have hn : wire f j ≠ (aux 2 : Wire W X) := by simp [wire,target,aux]
    simp [closed,hn,(wire_injective f).eq_iff]
  · intro A Ω _ _ s hn F
    obtain ⟨σ,hσ,hz,he⟩ := h.sound hn (A := closed f A) F
    have hh := r.read hσ (fun w hw => hz w (Or.inl hw))
    have hx : (display P f).values F = counts f (main σ) := funext (observe he)
    refine ⟨fun _ _ => (he.same _).trans (he.same _).symm,by rw [hx]; exact u.read _ hh,?_⟩
    intro j hj
    rw [hx]
    apply Guard.none
    intro i hi
    have hf := hz (wire f j) (Or.inr (Set.mem_image_of_mem _ hj)) i
    exact Bool.false_ne_true (hf.symm.trans hi)
  · intro A s z hz ho
    refine Rack.combine (s,z) hz ?_ ho
    intro p hp hA
    obtain ⟨τ,ht,ht'⟩ := u.write p hp
    rw [← ht'] at hA ⊢
    exact emit h ht hA

def watch : J ↪ Pool J a b := ⟨out,out_injective⟩

theorem Plan.book [Fintype I] [Fintype J] [Nonempty J] (T : Plan B a b t) :
    ∃ K : Book (Pool J a b), K.Small 8 ∧ K.cost ≤ Plan.cost b (Fintype.card I) (Fintype.card J) t ∧
      Makes K watch (generators B) := by
  obtain ⟨K,hk,hc,he⟩ := T.compile
  refine ⟨K,hk,hc,fun σ hσ => T.sound ((he ..).mp hσ),?_⟩
  rintro ⟨s,z⟩ ⟨i,hi,hz⟩
  change s = _ at hi
  subst s
  obtain ⟨σ,hσ,hh⟩ := T.pure i hz
  exact ⟨σ,(he ..).mpr hσ,hh⟩

theorem realize [Fintype W] [Fintype X] {U : Set (Record J)} {f : J ↪ W}
    (r : Guard.Rare L v Q M) (hl : L.Small d)
    (hk : K.Small d) (ht : K.cost ≤ t) (u : Makes K f U) (g : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (R : Rack J V),
      Fintype.card V ≤ Guard.fee d g (Fintype.card W) (Fintype.card X) M t L.cost ∧
      R.Works (AddSubmonoid.closure U) Q (cap (d+2)) g := by
  have h := (Guard.build hk hl v M).weaken le_rfl
    (show _ ≤ Guard.work M t L.cost by unfold Guard.work; omega)
  obtain ⟨V,i,j,P,hv,hp,hp'⟩ := pinned_rule h g
  refine ⟨V,i,j,display P f,?_,device r hp hp' u⟩
  simpa only [Wire,Fintype.card_sum,Fintype.card_fin,← add_assoc,Guard.fee] using hv

end FracDenom.Tray
