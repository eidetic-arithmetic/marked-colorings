/-
The finite criterion, without any assumption that a mark
is present. An auxiliary site is forgotten in the end.
-/
import FracDenom.TableSeveral

open SimpleGraph Finset
namespace FracDenom.Interpolation
variable {V I J : Type} {G : SimpleGraph V} {a : I → V} {t : ℕ}
    {f : ℕ → ℕ} {E : Finset ℕ} {R : Record f I} {S : Record f J}

theorem Report.thin (h : Report G a f E R) (hb : Basis f)
    {σ : J → I} (hi : Function.Injective σ)
    (e : ∀ s ∈ E, ∀ X, R s X ↔ S s (X ∘ σ)) :
    Report G (a ∘ σ) f E S := by
  classical
  refine ⟨fun _ _ hx => h.floor hx,?_,?_⟩
  · intro s X
    rw [supports_thin]
    constructor
    · rintro ⟨Y,hy,rfl⟩ hs
      exact (e s hs Y).mp ((h.budget ..).mp hy hs)
    intro hh
    have : Nonempty (Palette (f s) s) := palette_nonempty (by have := hb.room s; omega)
    let Y := Function.extend σ X (fun _ => Classical.choice this)
    have hY : Y ∘ σ = X := funext fun i => hi.extend_apply X (fun _ => Classical.choice this) i
    exact ⟨Y,(h.budget ..).mpr (fun hs => (e s hs _).mpr (by rw [hY]; exact hh hs)),hY⟩
  intro s n hn X
  have : Nonempty (Palette n s) := palette_nonempty (by have := hb.room s; omega)
  let Y := Function.extend σ X (fun _ => Classical.choice this)
  exact supports_thin.mpr ⟨Y,h.extra hn Y,funext fun i =>
    hi.extend_apply X (fun _ => Classical.choice this) i⟩

theorem Report.invariant (h : Report G a f E R) (ht : t ∈ E) : Invariant (R t) :=
  fun X hx p => (h.budget ..).mp (supports_invariant G a _ _ X ((h.budget ..).mpr
    (fun _ => hx)) p) ht

theorem criterion [Fintype I] (h : Basis f) (ht : ∀ t ∈ E, Rich f t) :
    Provides f E R ↔ ∀ t ∈ E, Invariant (R t) := by
  constructor
  · rintro ⟨_,_,_,u⟩
    obtain ⟨_,_,_,_,_,_,r⟩ := u 0
    exact fun _ e => r.invariant e
  intro hr
  let S : Record f (Option I) := fun s X => R s (X ∘ some)
  have hs : ∀ t ∈ E, Invariant (S t) :=
    fun t he X hx p => hr t he (X ∘ some) hx p
  obtain ⟨d,A,B,u⟩ := many_sites h ht hs
  refine ⟨d,A,B,fun g => ?_⟩
  obtain ⟨V,i,G,a,hg,hv,k⟩ := u g
  exact ⟨V,i,G,_,hg.thin (Option.some_injective I),hv,
    k.thin h (Option.some_injective I) (fun _ _ _ => Iff.rfl)⟩

end FracDenom.Interpolation
