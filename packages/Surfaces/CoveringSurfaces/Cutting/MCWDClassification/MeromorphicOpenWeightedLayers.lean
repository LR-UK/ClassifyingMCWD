module
public import MCWDClassification.CompactAnalyticFibreLocalConstancy
public import MCWDClassification.MeromorphicCompactUniformValence
public import MCWDClassification.MeromorphicRadialCutExhaustion
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The actual analytic sheets over a compact regular source have OPEN
positive weighted layers, a uniform finite maximum, lower semicontinuity,
and locally constant weighted count off the actual mapped source frontier.
No sheet/layer regularity certificate is assumed. -/
theorem weighted_fibre_layers_on_compact_regular_source
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (C : Set ℂ) (hC : IsOpen C) (hK : IsCompact (closure C))
    (hreg : closure C ⊆ f.regularSet) :
    LowerSemicontinuous (MCWDClassification.fibreMultiplicity f.representative C) ∧
      (∀ m : ℕ,IsOpen {y : ℂ | (m : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ∧
      IsLocallyConstant (fun y : ↥((f.representative '' frontier C)ᶜ) =>
        MCWDClassification.fibreMultiplicity f.representative C y) ∧
      ∃ N : ℕ,∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞) := by
  have hf := f.analyticOnNhd_regularSet.mono hreg
  have hnc : ∀ z ∈ closure C,¬ ∀ᶠ w in 𝓝 z,f.representative w = f.representative z :=
    fun z _ => f.not_eventually_const hn z
  refine ⟨MCWDClassification.lowerSemicontinuous_fibreMultiplicity_of_compact_closure hC hK hf hnc,
    MCWDClassification.isOpen_fibreMultiplicity_superlevel_of_compact_closure hC hK hf hnc,
    MCWDClassification.fibreMultiplicity_isLocallyConstant_off_compact_boundary hC hK hf hnc,?_⟩
  obtain ⟨N,hN⟩ := f.exists_uniform_weighted_valence_compact_regular hn hK hreg
  exact ⟨N,hN C subset_closure⟩

/-- SAME actual marked circle cuts used in the Bolsch length-area sequence:
weighted analytic valence has open sheets and locally constant values off
the boundary image. Compact regular closure is proved from the actual target,
not an added source certificate. -/
theorem forwardComponent_compact_target_radial_cut_weighted_layers
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (r : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) r) a
    LowerSemicontinuous (MCWDClassification.fibreMultiplicity f.representative C) ∧
      (∀ m : ℕ,IsOpen {y : ℂ | (m : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ∧
      IsLocallyConstant (fun y : ↥((f.representative '' frontier C)ᶜ) =>
        MCWDClassification.fibreMultiplicity f.representative C y) ∧
      ∃ N : ℕ,∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞) := by
  obtain ⟨hK,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a r
  exact f.weighted_fibre_layers_on_compact_regular_source hn _
    ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn hK hreg
end WanderingDynamics.PlaneMeromorphicMap
