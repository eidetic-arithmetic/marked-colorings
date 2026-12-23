/-
Every cut misses a step on an odd closed walk. Record both
the bound and attainment in the balanced slice.
-/
import FracDenom.StretchSpectrum
import FracDenom.ExcessOpt

open SimpleGraph Finset
namespace FracDenom.Stretch
open Tables

variable {V M : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Cuts V} {l s D : ℕ} {x y : V}

omit [Fintype V] in
theorem bad_step (x y z : V) (n : ℕ) (S : Finset V)
    (h : wrong (n+1) x z S) : wrong 1 x y S ∨ wrong n y z S := by
  have h' : (n+1)%2 = 0 ↔ n%2 ≠ 0 := by omega
  simp only [wrong,h'] at *
  by_cases hn : n%2 = 0 <;> simp [hn] at * <;> tauto

theorem Covers.walk (h : Covers G D w) (p : G.Walk x y) :
    cost w p.length x y ≤ p.length*D := by
  induction p with
  | nil => rw [cost,sum_filter]; simp [wrong]
  | @cons i j k he p ih =>
    rw [Walk.length_cons,Nat.succ_mul,add_comm (p.length*D)]
    refine le_trans ?_ (Nat.add_le_add (h he) ih)
    rw [cost,cost,cost,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    by_cases hz : wrong (p.length+1) i k S
    · rw [ite_eq_left hz]
      rcases bad_step _ j _ _ _ hz with he|he <;> simp [he]
    simp [hz]

theorem Covers.limit (h : Covers G D w) (hl : Two.Loop G l) :
    count w ≤ (2*l+1)*D := by
  obtain ⟨x,p,hp⟩ := hl
  have hw := h.walk p
  rw [hp] at hw
  simpa [cost,sum_filter,wrong,show (2*l+1)%2 ≠ 0 by omega,count] using hw

structure Leader (G : SimpleGraph V) (P : ℕ) (w : Cuts V) : Prop where
  balanced : ∃ k, Flat k 0 w
  bound : Covers G P w
  best : ∀ v : Cuts V, ∀ k, Flat k 0 v → Covers G P v → count v ≤ count w

theorem leader (hl : Two.Loop G l) (P : ℕ) : ∃ w, Leader G P w := by
  classical
  let ok := fun n => ∃ (w : Cuts V) (k : ℕ), Flat k 0 w ∧ Covers G P w ∧ count w = n
  let S := (range ((2*l+1)*P+1)).filter ok
  have hh : S.Nonempty := by
    have he : ok 0 :=
      ⟨0,0,⟨by simp [count],fun i => by simp [load]⟩,fun _ _ _ => by simp [cost],by simp [count]⟩
    exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),he⟩⟩
  obtain ⟨w,k,hf,hb,hc⟩ := (mem_filter.mp (S.max'_mem hh)).2
  refine ⟨w,⟨k,hf⟩,hb,fun v j hj hv => ?_⟩
  rw [hc]
  exact le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hv.limit hl)),
    v,j,hj,hv,rfl⟩)

variable [Fintype M] [DecidableEq M] {P : ℕ} {a : M → V} {z : Record M}

theorem Frame.count {d : ℕ} (hz : Frame G a D d z) :
    ∃ w, Flat z.1 d w ∧ Covers G D w ∧ Across.size z = Stretch.count w := by
  have hh := hz.size
  obtain ⟨w,hw,hc,_⟩ := hz
  exact ⟨w,hw,hc,hh.trans hw.size.symm⟩

theorem Leader.ceiling (hw : Leader G P w) (hz : Frame G a P 0 z) :
    Across.size z ≤ count w := by
  obtain ⟨v,hv,hc,he⟩ := hz.count
  exact he.trans_le (hw.best _ _ hv hc)

theorem Leader.offer (hw : Leader G P w) (a : M → V) :
    ∃ z, Frame G a P 0 z ∧ Across.size z = count w := by
  obtain ⟨s,hs⟩ := hw.balanced
  exact ⟨(s,Tables.observe a w),⟨w,hs,hw.bound,rfl⟩,observed_count ..⟩

end FracDenom.Stretch
