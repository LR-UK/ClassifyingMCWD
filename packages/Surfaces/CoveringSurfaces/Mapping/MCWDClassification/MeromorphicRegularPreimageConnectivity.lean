module
public import MCWDClassification.CompactSourceFillingConnectivity
public import MCWDClassification.MeromorphicRegularTargetSourceFilling
public import MCWDClassification.RadialComponentConnectivity
@[expose] public section
noncomputable section
open Set Function Metric
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The actual marked preimage of a regular target has connectivity at most
that of the original Fatou source, with NO properness assumption. The
compact filling, hole witnesses and exhaustion comparison are all proved. -/
theorem forwardComponent_regular_target_preimage_connectivity_le_source
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (hreg : ∀ x ∈ MCWDClassification.sphereComplement Ω,
      ∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (MCWDClassification.sphereComplement Ω) x) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    MCWDClassification.sphereConnectivity (connectedComponentIn W a) ≤
      MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let G := connectedComponentIn W a
  have hGo : IsOpen G := (f.forwardComponent_target_preimage_isOpen hz n hΩ).connectedComponentIn
  have hGc : IsConnected G := isConnected_connectedComponentIn_iff.mpr ha
  have hGU : G ⊆ (f.forwardComponent z n : Set ℂ) := (connectedComponentIn_subset W a).trans inter_subset_left
  apply MCWDClassification.sphereConnectivity_le_of_compact_source_filling hGo hGc hGU
  intro A hAo hAc hAk hAU hAF
  exact f.forwardComponent_marked_preimage_compact_source_filling hn hz n a hreg hAo hAc hAk hAU hAF

/-- The SAME actual radial cut is bounded by the ORIGINAL source
connectivity when the fixed target is regular in its next Fatou component.
This discharges the source comparison used in the nonproper Ahlfors limit. -/
theorem forwardComponent_regular_target_radial_cut_connectivity_le_source
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (hreg : ∀ x ∈ MCWDClassification.sphereComplement Ω,
      ∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (MCWDClassification.sphereComplement Ω) x)
    {R : ℝ} (hR : 0 < R) (haR : ‖a‖ < R) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    MCWDClassification.sphereConnectivity (connectedComponentIn (W ∩ ball (0 : ℂ) R) a) ≤
      MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) := by
  exact (f.forwardComponent_target_radial_cut_connectivity_le_marked_preimage hz n hΩ ha hR haR).trans
    (f.forwardComponent_regular_target_preimage_connectivity_le_source hn hz n hΩ ha hreg)
end WanderingDynamics.PlaneMeromorphicMap
