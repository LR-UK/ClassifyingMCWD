module
public import MCWDClassification.MeromorphicRadialCutArea

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology

namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual finite-target preimage inside a Fatou component is open,
using analyticity on the regular source rather than continuity of junk pole
values of the plane representative. -/
theorem forwardComponent_target_preimage_isOpen
    (f : PlaneMeromorphicMap) {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsOpen ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) := by
  let U := f.forwardComponent z n
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  exact ((f.analyticOnNhd_regularSet.mono hUreg).continuousOn).isOpen_inter_preimage U.isOpen hΩ

/-- Actual marked radial cuts exhaust every compact part of the SAME
connected target-preimage component. No cofinality is an assumed field. -/
theorem forwardComponent_target_radial_cuts_exhaust_compacts
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {K : Set ℂ} (hK : IsCompact K)
    (hKG : K ⊆ connectedComponentIn
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) a) :
    ∀ᶠ r : ℝ in atTop, K ⊆ connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) r) a := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let G := connectedComponentIn W a
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hG : IsOpen G := hW.connectedComponentIn
  have hGc : IsConnected G := isConnected_connectedComponentIn_iff.mpr ha
  have hGa : a ∈ G := mem_connectedComponentIn ha
  have hcuts := MCWDClassification.bolsch_radial_cut_eventually_contains_compact
    hG hGc hK hKG hGa (0 : ℂ)
  filter_upwards [hcuts] with r hr
  exact hr.trans (connectedComponentIn_mono a
    (inter_subset_inter_left _ (connectedComponentIn_subset W a)))

/-- Relative boundaries of the actual Fatou-preimage cuts are supported on
the cutting circle. Sectionally analytic regularity is not assumed here. -/
theorem forwardComponent_target_radial_cut_relative_frontier
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) (r : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    frontier (connectedComponentIn (W ∩ ball (0 : ℂ) r) a) ∩ W ⊆ sphere (0 : ℂ) r := by
  exact MCWDClassification.bolsch_radial_cut_relative_frontier_subset_sphere
    (f.forwardComponent_target_preimage_isOpen hz n hΩ) a 0 r

end WanderingDynamics.PlaneMeromorphicMap
