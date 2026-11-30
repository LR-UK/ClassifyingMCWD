module
public import MCWDClassification.External.WanderingDynamics.RealisationGeometry
public import MCWDClassification.External.WanderingDynamics.Triangles
public import FunctionTheory.Smooth.DisjointPatch
public import FunctionTheory.Topology.LocallyFiniteCompactFamily

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- The row conjugacies assemble into a global smooth change of coordinates.
The exact conjugacy, markings, displacement bounds and complex
differentiability on the compact sets all survive the gluing. -/
theorem exists_glued_model_conjugacy
    {Φ : MarkedHolomorphicSystem} (Γ : RealisationGeometry Φ)
    (T : InfiniteTriangle Φ)
    (hU : ∀ n, closure (T.neighborhood n).carrier ⊆ Γ.working n)
    (f : ℂ → ℂ) (θ : ℕ → ℂ ≃ₜ ℂ) (ε : ℕ → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (θ n : ℂ → ℂ))
    (hi : ∀ n, ContDiff ℝ ∞ ((θ n).symm : ℂ → ℂ))
    (hout : ∀ n, EqOn (θ n : ℂ → ℂ) id (T.neighborhood n).carrierᶜ)
    (hmark : ∀ n, EqOn (θ n : ℂ → ℂ) id (Φ.marks n))
    (hbound : ∀ n z, z ∈ Φ.compactSet n → ‖θ n z - z‖ ≤ ε n)
    (hcomplex : ∀ n a, a ∈ Φ.compactSet n → DifferentiableAt ℂ (θ n : ℂ → ℂ) a)
    (himage : ∀ n, MapsTo (θ n) (Φ.compactSet n) (T.neighborhood n).carrier)
    (hconj : ∀ n a, a ∈ Φ.compactSet n →
      f (θ n a) = θ (n + 1) (Φ.eval n a)) :
    ∃ Θ : ℂ ≃ₜ ℂ,
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      (∀ n, EqOn (Θ : ℂ → ℂ) (θ n : ℂ → ℂ) (T.neighborhood n).carrier) ∧
      EqOn (Θ : ℂ → ℂ) id (⋃ n, (T.neighborhood n).carrier)ᶜ ∧
      ∀ n,
        EqOn (Θ : ℂ → ℂ) id (Φ.marks n) ∧
        (∀ a ∈ Φ.compactSet n, ‖Θ a - a‖ ≤ ε n) ∧
        (∀ a ∈ Φ.compactSet n, DifferentiableAt ℂ (Θ : ℂ → ℂ) a) ∧
        MapsTo Θ (Φ.compactSet n) (T.neighborhood n).carrier ∧
        ∀ a ∈ Φ.compactSet n, f (Θ a) = Θ (Φ.eval n a) := by
  have hpair : Pairwise (fun i j => Disjoint
      (closure (T.neighborhood i).carrier) (closure (T.neighborhood j).carrier)) :=
    fun i j hij => (Γ.disjoint_closures hij).mono
      ((hU i).trans subset_closure) ((hU j).trans subset_closure)
  have hescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ (T.neighborhood n).carrier, R < ‖z‖ := by
    intro R
    filter_upwards [Γ.escape R] with n hn
    exact fun z hz => hn z (hU n (subset_closure hz))
  obtain ⟨Θ, hΘs, hΘi, hΘ, hΘout⟩ :=
    FunctionTheory.exists_disjoint_smooth_homeomorph
      (fun n => (T.neighborhood n).carrier) θ
      (FunctionTheory.locallyFinite_of_uniform_norm_escape _ hescape) hpair hout hs hi
  refine ⟨Θ, hΘs, hΘi, hΘ, hΘout, ?_⟩
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact (hΘ n ((T.neighborhood n).contains_marks ha)).trans (hmark n ha)
  · intro a ha
    rw [hΘ n ((T.neighborhood n).contains_compact ha)]
    exact hbound n a ha
  · intro a ha
    have he : (Θ : ℂ → ℂ) =ᶠ[𝓝 a] (θ n : ℂ → ℂ) := by
      filter_upwards [(T.neighborhood n).isOpen.mem_nhds
        ((T.neighborhood n).contains_compact ha)] with z hz
      exact hΘ n hz
    exact (hcomplex n a ha).congr_of_eventuallyEq he
  · intro a ha
    rw [hΘ n ((T.neighborhood n).contains_compact ha)]
    exact himage n ha
  · intro a ha
    rw [hΘ n ((T.neighborhood n).contains_compact ha), hconj n a ha]
    exact (hΘ (n + 1) ((T.neighborhood (n + 1)).contains_compact
      (Φ.mapsTo_eval_compact n ha))).symm

end WanderingDynamics
