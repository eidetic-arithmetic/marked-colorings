/-
One independent Walsh bank implements y = q x at all integral scales,
with no increase in the trial budget beyond y ≤ s.
-/
import FracDenom.CountImage

open Finset
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 1000000

namespace FracDenom.Direct
open Base3 Sectors WalshCircuit.DigitBank
variable {q h s : ℕ}

def ProductRow (q s : ℕ) (x : Bool → ℕ) :=
  x false ≤ s ∧ x true ≤ s ∧ x true = q*x false

namespace ProductRow

def simple (q : ℕ) : Count.Prog (Bool ⊕ Fin (q+1)) :=
  ⟨[(.inl true,.inr (Fin.last q))],List.ofFn fun j : Fin q =>
    (.inr j.castSucc,.inl false,.inr j.succ),[],[.inr 0]⟩

lemma simple_iff (x : Bool → ℕ) :
    (∃ u, (simple q).Sol s u ∧ ∀ i, u (.inl i) = x i) ↔ ProductRow q s x := by
  constructor
  · rintro ⟨u,⟨⟨he,ha,-,hz⟩,hb⟩,hx⟩
    have hi (j : Fin (q+1)) : u (.inr j) = j.val * x false := by
      induction j using Fin.induction with
      | zero => simpa using hz _ (List.mem_singleton.mpr rfl)
      | succ j ih =>
        have hj : u (.inr j.castSucc) + u (.inl false) = u (.inr j.succ) :=
          ha _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
        rw [← hj,ih,hx,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]
    refine ⟨(hx _).symm.trans_le (hb _).2,(hx _).symm.trans_le (hb _).2,?_⟩
    exact (hx _).symm.trans ((he _ (List.mem_singleton.mpr rfl)).trans (hi _))
  · rintro ⟨h1,h2,h3⟩
    refine ⟨Sum.elim x (fun j => j.val * x false),⟨⟨?_,?_,?_,?_⟩,?_⟩,fun _ => rfl⟩
    · simpa [simple]
    · intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      simp [Nat.succ_mul]
    · simp [simple]
    · simp [simple]
    · rintro ((_|_)|j)
      · exact ⟨Nat.zero_le _,h1⟩
      · exact ⟨Nat.zero_le _,h2⟩
      · rw [h3] at h2
        exact ⟨Nat.zero_le _,(Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)).trans h2⟩

lemma direct (q : ℕ) : Compiles (ProductRow q) (cost (simple q)) :=
  ((Compiles.program (simple q)).restrict Sum.inl Sum.inl_injective).weaken
    le_rfl (fun _ _ => simple_iff)

noncomputable def ports (h q : ℕ) : Bool → SW h q false
  | false => unitWire h q false
  | true => outWire h q false

lemma injective (h q : ℕ) : Function.Injective (ports h q) := by
  intro i j
  cases i <;> cases j <;> simp [ports,outWire,unitWire,readWire,unitV,prefixV,SectorProg.wv]

lemma walsh_iff (hr : 4 ≤ r h) (hq : r h ≤ q)
    (hu : q < (r h)^(r h)) (hs : 0 < s) (x : Bool → ℕ) :
    Reads (WalshCircuit.DigitBank.system h q false) (ports h q) s x ↔ ProductRow q s x := by
  constructor
  · intro h'
    refine ⟨h'.bounded false,h'.bounded true,?_⟩
    obtain ⟨σ,hσ,hf⟩ := h'
    let p := fun _ : Fin s => 1/(s : ℝ)
    have e : mass p σ (ports h q true) = q * mass p σ (ports h q false) :=
      (WalshCircuit.DigitBank.system_sound h q false p σ hu (batch_uniform hσ hs)).1
    unfold p at e
    rw [uniform_mass,uniform_mass,hf,hf,← mul_div_assoc] at e
    exact_mod_cast (div_left_inj₀ (by positivity : (s:ℝ) ≠ 0)).mp e
  · rintro ⟨-,hb,he⟩
    rw [he] at hb
    obtain ⟨σ,hok,hc,hi,ho⟩ := WalshCircuit.DigitBank.system_complete h q false s (x false) hr hb hu
      ((Nat.mul_le_mul_right _ hq).trans hb) (by simp)
    exact ⟨σ,⟨hok,hc⟩,fun i => by cases i; exact hi; exact ho.trans he.symm⟩

lemma walsh (hr : 4 ≤ r h) (hq : r h ≤ q) (hu : q < (r h)^(r h)) :
    Compiles (ProductRow q) (31000 * (r h : ℝ)) := by
  classical
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,WalshCircuit.DigitBank.system h q false,ports h q,
    injective _ _,?_,fun _ => walsh_iff hr hq hu⟩
  have he := WalshCircuit.DigitBank.system_card h q false
  simp only [Tab,Wire,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,
    Fintype.card_bool,Fintype.card_fin] at he ⊢
  norm_cast
  omega

theorem compile (q : ℕ) : Compiles (ProductRow q) (372000 * forcingSize q) := by
  by_cases hl : 4 ≤ q
  · obtain ⟨h,hr,hq,hu,hb⟩ := exists_radix q hl
    exact (walsh hr hq hu).weaken (by unfold r; linarith) (fun _ _ _ => Iff.rfl)
  · have he : cost (simple q) ≤ 200 := by
      simp only [cost,simple,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
        List.length_cons,List.length_nil,List.length_ofFn]
      omega
    refine (direct q).weaken ?_ (fun _ _ _ => Iff.rfl)
    have hc : (cost (simple q) : ℝ) ≤ 200 := by exact_mod_cast he
    linarith [forcingSize_ge_one q]

end ProductRow
end FracDenom.Direct
