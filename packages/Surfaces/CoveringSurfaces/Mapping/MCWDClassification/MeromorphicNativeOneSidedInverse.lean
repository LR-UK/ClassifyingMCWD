module
public import MCWDClassification.AnalyticOneSidedBoundaryInverse
public import MCWDClassification.NetworkSourceTargetCells
public import MCWDClassification.MeromorphicRadialCutExhaustion
public import MCWDClassification.MeromorphicAnalyticMultiplicityArea
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- At an ACTUAL interior boundary preimage over an original regular cut,
derive a holomorphic inverse mapping every sufficiently small INWARD target
point into the SAME native source piece. Criticality/analyticity and the
actual target assignment are discharged from original Fatou/cut geometry.
Only genuine occupied target-chart data remain ordinary local geometry. -/
theorem forwardComponent_native_piece_one_sided_boundary_inverse
    {ι : Type*} (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (i : ι)
    (havoid : Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
    ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
      ∀ v ∈ C ∩ closure D,f.representative v ∈ A i →
      ∀ (e : ℂ ≃ₜ ℂ) (W : Set ℂ),e (f.representative v) = 0 → IsOpen W →
        f.representative v ∈ W → (∀ w ∈ W,w ∈ Δ ↔ 0 < (e w).im) →
      ∃ (q : OpenPartialHomeomorph ℂ ℂ) (O : Set ℂ),v ∈ q.source ∧
        (q : ℂ → ℂ) = f.representative ∧
        AnalyticOnNhd ℂ q q.source ∧ AnalyticOnNhd ℂ q.symm q.target ∧
        IsOpen O ∧ f.representative v ∈ O ∧ O ⊆ q.target ∧
        ∀ w ∈ O ∩ Δ,q.symm w ∈ D ∧ f.representative (q.symm w) = w := by
  dsimp only
  intro x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
  intro v hv hvi e W he0 hW hvW hside
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  obtain ⟨_hCk,hCreg,_harea⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hvreg : v ∈ f.regularSet := hCreg (subset_closure hv.1)
  have hvU : v ∈ U := (connectedComponentIn_subset _ _ hv.1).1.1
  have hd : deriv f.representative v ≠ 0 := by
    intro hzero
    exact disjoint_left.mp havoid hvi ⟨v,⟨hvU,hzero⟩,rfl⟩
  have hm : MapsTo f.representative D Δ := mapsTo_iff_image_subset.mpr
    (f.forwardComponent_radial_network_piece_maps_to_target_cell hn hz n Ω hΩk hΩV a R (⋃ j,A j) x hx)
  have hΔA : Disjoint Δ (⋃ j,A j) := disjoint_left.mpr (fun _ hw hA =>
    (connectedComponentIn_subset _ _ hw).2 hA)
  exact MCWDClassification.exists_analytic_one_sided_boundary_inverse hC hv.1 hv.2 hm hΔA
    (f.analyticOnNhd_regularSet v hvreg) hd e he0 hW hvW hside
end WanderingDynamics.PlaneMeromorphicMap
