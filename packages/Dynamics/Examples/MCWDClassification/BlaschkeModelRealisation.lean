module
public import MCWDClassification.BlaschkeModelTranslatedDomains
public import MCWDClassification.External.WanderingDynamics.EscapingRealisationOnDomains

@[expose] public section
open Set Metric Filter Function
open scoped Topology ContDiff
noncomputable section
namespace MCWDClassification

/-- Retained actual output of the existing WanderingDynamics realisation,
so the subsequent component and metric arguments use one meromorphic map
and the same smooth global coordinate. None of the eventual-isometry
conclusions of Theorem 1.6 are assumed here. -/
structure BlaschkeModelRealisation (D : ModelInfiniteHoleData) where
  map : WanderingDynamics.PlaneMeromorphicMap
  coordinate : ℂ ≃ₜ ℂ
  nonrational : ¬ FunctionTheory.IsRationalMeromorphic map.representative
  smooth : ContDiff ℝ ∞ (coordinate : ℂ → ℂ)
  smooth_inverse : ContDiff ℝ ∞ (coordinate.symm : ℂ → ℂ)
  conformal : ∀ n z, z ∈ D.translatedDomain n → ConformalAt (coordinate : ℂ → ℂ) z
  conjugacy : ∀ n z, z ∈ D.translatedCompact n →
    map.representative (coordinate z) =
      coordinate (WanderingDynamics.translatedBlaschke D.blaschke n z)
  julia_boundary : ∀ n, frontier (coordinate '' D.translatedCompact n) ⊆ map.juliaSet
  fatou_interior : ∀ n, interior (coordinate '' D.translatedCompact n) ⊆ map.fatouSet
  wandering_compacts : ∀ n, map.IsWanderingCompact (coordinate '' D.translatedCompact n)
  uniform_escape : ∀ n, ComplexDynamics.EscapesUniformlyOn map.representative
    (coordinate '' D.translatedCompact n)
  /-- Retain the actual complex differentiability supplied by the existing
  realisation theorem; Mathlib's real-conformal predicate alone also allows
  antiholomorphic maps. -/
  holomorphic_on_compacts : ∀ n z, z ∈ D.translatedCompact n →
    DifferentiableAt ℂ (coordinate : ℂ → ℂ) z

namespace BlaschkeModelRealisation

/-- Apply the source's cited realisation theorem to the actual translated
closures, using its existing open-domain version and no assumptions of
fullness or simple connectivity of these compact sets. -/
theorem nonempty (D : ModelInfiniteHoleData) : Nonempty (BlaschkeModelRealisation D) := by
  obtain ⟨Ω, hΩ, hinc, hhol, hopen⟩ := D.exists_translated_model_neighbourhoods
  obtain ⟨G, Θ, hnr, hs, hi, _, hconf, H⟩ :=
    WanderingDynamics.exists_escaping_realisation_on_domains
      D.translatedCompact Ω D.isCompact_translatedCompact hΩ hinc
      (fun n z => WanderingDynamics.translatedBlaschke D.blaschke n z) hhol hopen
      (fun n _z hz => D.mapsTo_translatedCompact n hz)
      (fun n _z hz => D.mapsTo_frontier_translatedCompact n hz)
      D.translatedCompacts_disjoint D.translatedCompacts_escape
      (fun _ => ∅) (fun _ => finite_empty) (fun _ => empty_subset _)
      (fun _ => 1) (fun _ => by norm_num)
  have hconj : ∀ n z, z ∈ D.translatedCompact n →
      G.representative (Θ z) = Θ (WanderingDynamics.translatedBlaschke D.blaschke n z) := by
    intro n
    rcases H n with ⟨_, _, _, hc, _, _, _, _⟩
    exact hc
  have hw : ∀ n, G.IsWanderingCompact (Θ '' D.translatedCompact n) := by
    intro n
    rcases H n with ⟨_, _, _, _, _, _, _, hw⟩
    exact hw
  refine ⟨⟨G, Θ, hnr, hs, hi, ?_, hconj, fun n => (hw n).2.2.2, ?_, hw, ?_, ?_⟩⟩
  · intro n z hz
    have hzint : z ∈ interior (D.translatedCompact n) := by
      rwa [D.interior_translatedCompact n]
    exact hconf z (interior_mono (subset_iUnion D.translatedCompact n) hzint)
  · intro n
    rcases H n with ⟨_, _, _, _, _, _, hf, _⟩
    exact hf
  · intro n
    rcases H n with ⟨_, _, _, _, _, he, _, _⟩
    exact he
  · intro n
    rcases H n with ⟨_, _, hd, _, _, _, _, _⟩
    exact hd

end BlaschkeModelRealisation
end MCWDClassification
