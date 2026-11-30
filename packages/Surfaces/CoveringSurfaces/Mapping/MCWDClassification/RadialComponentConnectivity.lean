module
public import MCWDClassification.SphereComponentConnectivity
public import MCWDClassification.SphereDiscComplementConnectivity
public import MCWDClassification.MeromorphicRadialCutExhaustion
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- The SAME marked intersection component is obtained after first taking
the original marked component. This is an equality of actual subsets. -/
theorem connectedComponentIn_inter_original_component
    {X : Type*} [TopologicalSpace X] {A B : Set X} {a : X} (ha : a ∈ A ∩ B) :
    connectedComponentIn (A ∩ B) a = connectedComponentIn (connectedComponentIn A a ∩ B) a := by
  have hinto : connectedComponentIn (A ∩ B) a ⊆ connectedComponentIn A a :=
    connectedComponentIn_mono a inter_subset_left
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ha)
    intro x hx
    exact ⟨hinto hx,(connectedComponentIn_subset (A ∩ B) a hx).2⟩
  · apply connectedComponentIn_mono a
    exact inter_subset_inter_left B (connectedComponentIn_subset A a)

/-- A genuine marked disk cut has spherical connectivity bounded by that
of the original open set. Both the component step and disk intersection
step are proved with infinity retained. -/
theorem radial_component_sphereConnectivity_le {D : Set ℂ} (hD : IsOpen D)
    (c : ℂ) {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : a ∈ D ∩ ball c r) :
    sphereConnectivity (connectedComponentIn (D ∩ ball c r) a) ≤ sphereConnectivity D :=
  (sphereConnectivity_connectedComponentIn_le (hD.inter isOpen_ball) ha).trans
    (sphereConnectivity_inter_disc_le D c hr)

/-- The sharper SAME-component bound used in the nonproper length-area
limit. No comparison with a larger original source domain is assumed. -/
theorem radial_component_sphereConnectivity_le_marked_component {D : Set ℂ} (hD : IsOpen D)
    (c : ℂ) {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : a ∈ D ∩ ball c r) :
    sphereConnectivity (connectedComponentIn (D ∩ ball c r) a) ≤
      sphereConnectivity (connectedComponentIn D a) := by
  rw [connectedComponentIn_inter_original_component ha]
  exact radial_component_sphereConnectivity_le hD.connectedComponentIn c hr
    ⟨mem_connectedComponentIn ha.1,ha.2⟩
end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual meromorphic target-preimage radial cuts satisfy the required
connectivity bound relative to their SAME marked preimage component.
The open preimage property is derived on the regular Fatou source. -/
theorem forwardComponent_target_radial_cut_connectivity_le_marked_preimage
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {R : ℝ} (hR : 0 < R) (haR : ‖a‖ < R) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    MCWDClassification.sphereConnectivity (connectedComponentIn (W ∩ ball (0 : ℂ) R) a) ≤
      MCWDClassification.sphereConnectivity (connectedComponentIn W a) := by
  exact MCWDClassification.radial_component_sphereConnectivity_le_marked_component
    (f.forwardComponent_target_preimage_isOpen hz n hΩ) 0 hR
      ⟨ha,by simpa only [mem_ball,dist_zero_right] using haR⟩
end WanderingDynamics.PlaneMeromorphicMap
