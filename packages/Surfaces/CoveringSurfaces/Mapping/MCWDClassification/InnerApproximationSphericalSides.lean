module
public import MCWDClassification.SphericalTraceSetLimits
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter Metric Bornology
open scoped Topology ENNReal
namespace MCWDClassification
/-- The required LIMIT passage for an actual inner bank normalization:
BOTH separated sides converge in spherical area and ORIGINAL fixed-affine
parameter trace. Relative closure containment and compact-cofinal inclusion
are the explicit remaining geometric obligations for constructed banks.
No trace-null boundary/slit assumption, image-measure replacement, Jordan
normalization or geometric approximation is asserted from these limits. -/
theorem inner_approximation_spherical_area_and_original_trace_limits
    {Ω W : Set ℂ} {A : ℕ → Set ℂ}
    (hΩ : IsOpen Ω) (hbΩ : IsBounded Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    (hA : ∀ n,IsOpen (A n)) (hAΩ : ∀ n,A n ⊆ Ω)
    (hcl : ∀ n,closure (A n) ∩ Ω ⊆ W)
    (hcore : ∀ K : Set ℂ,IsCompact K → K ⊆ W → ∀ᶠ n in atTop,K ⊆ A n) :
    Tendsto (fun n => ∫⁻ z in A n,ENNReal.ofReal (4/(1+‖z‖^2)^2)) atTop
      (𝓝 (∫⁻ z in W,ENNReal.ofReal (4/(1+‖z‖^2)^2))) ∧
    Tendsto (fun n => ∫⁻ z in Ω \ closure (A n),ENNReal.ofReal (4/(1+‖z‖^2)^2)) atTop
      (𝓝 (∫⁻ z in Ω \ W,ENNReal.ofReal (4/(1+‖z‖^2)^2))) ∧
    ∀ x v : ℂ,v ≠ 0 → ∀ J : Set ℝ,
      Tendsto (fun n => affineSphericalTrace x v J (A n)) atTop
        (𝓝 (affineSphericalTrace x v J W)) ∧
      Tendsto (fun n => affineSphericalTrace x v J (Ω \ closure (A n))) atTop
        (𝓝 (affineSphericalTrace x v J (Ω \ W))) := by
  obtain ⟨hinner,houter⟩ := inner_approximation_both_sides_eventual_mem_iff hAΩ hcl hcore
  have hmOuter (n : ℕ) : MeasurableSet (Ω \ closure (A n)) :=
    hΩ.measurableSet.diff isClosed_closure.measurableSet
  have hmComp : MeasurableSet (Ω \ W) := hΩ.measurableSet.diff hW.measurableSet
  refine ⟨tendsto_spherical_area_of_eventual_mem_iff hΩ.measurableSet hbΩ hW.measurableSet
    (fun n => (hA n).measurableSet) hWΩ hAΩ hinner,
    tendsto_spherical_area_of_eventual_mem_iff hΩ.measurableSet hbΩ hmComp hmOuter
      sdiff_subset (fun _ => sdiff_subset) houter,?_⟩
  intro x v hv J
  exact ⟨tendsto_affineSphericalTrace_of_eventual_mem_iff hΩ.measurableSet hbΩ hW.measurableSet
      (fun n => (hA n).measurableSet) hWΩ hAΩ hinner x v hv J,
    tendsto_affineSphericalTrace_of_eventual_mem_iff hΩ.measurableSet hbΩ hmComp hmOuter
      sdiff_subset (fun _ => sdiff_subset) houter x v hv J⟩
end MCWDClassification
