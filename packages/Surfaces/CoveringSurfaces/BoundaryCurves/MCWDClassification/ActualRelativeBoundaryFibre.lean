module
public import MCWDClassification.CircleSeamFibreAccounting
public import MCWDClassification.MeromorphicPhysicalBoundaryImage
@[expose] public section
noncomputable section
open Set Metric
namespace WanderingDynamics.PlaneMeromorphicMap

/-- At an interior target value, EVERY full source-frontier preimage belongs
to the actual relative frontier. Outside the one seam IMAGE, it is also
represented in the ORIGINAL open angular fundamental interval. This is an
exact equality of source-point fibres, not an image-trace cardinal count. -/
theorem forwardComponent_relative_boundary_fibre_eq_original_angular_fibre
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (a : ℂ) {R : ℝ} (hR : 0 < R) (y : ℂ) (hy : y ∈ Ω)
    (hseam : y ≠ f.representative (circleMap 0 R Real.pi)) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let S := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    (frontier C ∩ f.representative ⁻¹' {y} = {p ∈ frontier C ∩ W | f.representative p = y}) ∧
      (frontier C ∩ f.representative ⁻¹' {y} =
        {p ∈ circleMap 0 R '' S | f.representative p = y}) := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hKU : frontier C ⊆ U := by
    intro p hp
    have hpcl : p ∈ closure W := closure_mono
      ((connectedComponentIn_subset _ _).trans inter_subset_left) (frontier_subset_closure hp)
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV] at hpcl
    exact hpcl.1
  have hrel : frontier C ∩ f.representative ⁻¹' {y} =
      {p ∈ frontier C ∩ W | f.representative p = y} := by
    ext p
    constructor
    · rintro ⟨hp,hpy⟩
      have hpval : f.representative p = y := hpy
      exact ⟨⟨hp,hKU hp,by change f.representative p ∈ Ω; rw [hpval]; exact hy⟩,hpval⟩
    · rintro ⟨hp,hpy⟩
      exact ⟨hp.1,hpy⟩
  exact ⟨hrel,hrel.trans (MCWDClassification.circle_relative_fibre_eq_open_angular_fibre
    0 hR f.representative (frontier C ∩ W)
    (f.forwardComponent_radial_cut_relative_image_eq hn hz n hΩ hΩk hΩV a R).2 y hseam)⟩

end WanderingDynamics.PlaneMeromorphicMap

