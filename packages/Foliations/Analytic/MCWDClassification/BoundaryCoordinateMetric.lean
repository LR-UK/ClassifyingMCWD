module
public import MCWDClassification.DiscModelOrbitMinima
public import MCWDClassification.BoundaryStripCoordinates
public import MCWDClassification.DiscRotations

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The half-plane coordinate with the boundary pole and real centre used
in the paper's parabolic and hyperbolic group models. -/
def boundaryHalfPlane (a : Circle) (x : ℝ) (z : unitDisc) : UpperHalfPlane :=
  UpperHalfPlane.mk (boundaryCayley a z - (x : ℂ)) (boundaryCayley_sub_real_mem a x z.property)

/-- Every point of the model half-plane is represented in the disc. -/
theorem boundaryHalfPlane_surjective (a : Circle) (x : ℝ) :
    Surjective (boundaryHalfPlane a x) := by
  intro w
  have hw : (w : ℂ) + (x : ℂ) ∈ translationHalfPlane := by
    simpa [translationHalfPlane] using w.im_pos
  refine ⟨⟨boundaryCayleyInv a ((w : ℂ) + (x : ℂ)), boundaryCayleyInv_mapsTo a hw⟩, ?_⟩
  apply UpperHalfPlane.ext
  change boundaryCayley a (boundaryCayleyInv a ((w : ℂ) + (x : ℂ))) - (x : ℂ) = (w : ℂ)
  rw [boundaryCayley_boundaryCayleyInv a hw, add_sub_cancel_right]

/-- Rotation of the disc followed by a real translation of the half-plane
preserves precisely the hyperbolic distance already used for the coverings. -/
theorem boundaryHalfPlane_distance (a : Circle) (x : ℝ) (z w : unitDisc) :
    RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) =
      dist (boundaryHalfPlane a x z) (boundaryHalfPlane a x w) := by
  have hn : ‖(a : ℂ)⁻¹‖ = 1 := by simp
  let e := discRotationHomeomorph (a : ℂ)⁻¹ hn
  have he (v : unitDisc) : boundaryHalfPlane a x v = (-x) +ᵥ discHalfPlane (e v) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd, Complex.ofReal_neg]
    change boundaryCayley a v - (x : ℂ) = (-(x : ℂ)) +
      (RiemannDynamics.cayleyToHalfPlane ((a : ℂ)⁻¹ * (v : ℂ)))
    simp only [boundaryCayley]
    ring
  have hdist := holomorphic_disc_homeomorph_distance e
    (discRotation_holomorphic (a : ℂ)⁻¹ hn)
    (discRotation_holomorphic ((a : ℂ)⁻¹)⁻¹ (by simp)) z w
  rw [he z, he w, (UpperHalfPlane.isometry_real_vadd (-x)).dist_eq,
    ← disc_distance_eq_halfPlane_distance]
  exact hdist.symm

/-- The shifted logarithmic coordinate is exactly the boundary-strip
coordinate already used by the classification construction. -/
theorem boundaryHalfPlane_log (a : Circle) (x : ℝ) (z : unitDisc) :
    Complex.log (boundaryHalfPlane a x z : ℂ) = boundaryStrip a x z := rfl

end MCWDClassification


