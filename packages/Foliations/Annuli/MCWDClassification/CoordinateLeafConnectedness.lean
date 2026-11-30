module
public import MCWDClassification.DiscLeafMovingPoints
public import MCWDClassification.BoundaryStripCoordinates
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
namespace MCWDClassification

/-- A genuine coordinate on a convex domain has connected linear-coordinate
levels. This assertion concerns the coordinate itself, not its pullback
under a possibly noninjective limit map. -/
theorem coordinate_levelComponent_eq_level
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (a : unitDisc) :
    levelComponent (fun b : unitDisc => ℓ (φ b)) a =
      {b : unitDisc | ℓ (φ b) = ℓ (φ a)} := by
  apply Subset.antisymm (levelComponent_subset _ _)
  intro b hb
  obtain ⟨K, hK, hc, hdisc, haK, hbK, hu⟩ :=
    compact_coordinate_leaf_piece Ω hΩ φ ψ hψ hmψ hl hr ℓ a b
      a.property b.property (hmφ a.property) (hmφ b.property) hb.symm
  have hKi : K ⊆ id '' K := by simpa only [image_id] using (Subset.rfl : K ⊆ K)
  exact mem_subdomain_levelComponent_of_compact_pullback (ball (0 : ℂ) 1) id (ℓ ∘ φ)
    hK hdisc continuous_id.continuousOn (injective_id.injOn) hc hKi a b haK hbK haK hbK hu

/-- The perpendicular levels of the boundary-Cayley coordinate are whole
connected leaves in the disc. -/
theorem boundaryCayley_real_levelComponent (p : Circle) (a : unitDisc) :
    levelComponent (fun b : unitDisc => (boundaryCayley p b).re) a =
      {b : unitDisc | (boundaryCayley p b).re = (boundaryCayley p a).re} := by
  exact coordinate_levelComponent_eq_level translationHalfPlane (convex_halfSpace_im_gt 0)
    (boundaryCayley p) (boundaryCayleyInv p)
    (analyticOnNhd_boundaryCayleyInv p).continuousOn (boundaryCayley_mapsTo p)
    (boundaryCayleyInv_mapsTo p) (fun z hz => boundaryCayleyInv_boundaryCayley p hz)
    (fun z hz => boundaryCayley_boundaryCayleyInv p hz) Complex.reCLM.toLinearMap a

/-- The same connected-level statement for the perpendicular strip leaves. -/
theorem boundaryStrip_real_levelComponent (p : Circle) (x : ℝ) (a : unitDisc) :
    levelComponent (fun b : unitDisc => (boundaryStrip p x b).re) a =
      {b : unitDisc | (boundaryStrip p x b).re = (boundaryStrip p x a).re} := by
  have hc : Convex ℝ (translationStrip Real.pi) :=
    (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi)
  exact coordinate_levelComponent_eq_level (translationStrip Real.pi) hc
    (boundaryStrip p x) (boundaryStripInv p x)
    (analyticOnNhd_boundaryStripInv p x).continuousOn (boundaryStrip_mapsTo p x)
    (boundaryStripInv_mapsTo p x) (fun z hz => boundaryStripInv_boundaryStrip p x hz)
    (fun z hz => boundaryStrip_boundaryStripInv p x hz) Complex.reCLM.toLinearMap a

end MCWDClassification

