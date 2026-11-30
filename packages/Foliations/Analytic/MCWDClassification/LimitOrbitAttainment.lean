module
public import MCWDClassification.BoundaryCoordinateMinima
public import MCWDClassification.DiscOrbitDistance
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- A point of a set attains its hyperbolic distance from a exactly when
it is no farther away than any other point of that set. -/
theorem discInfDist_eq_distance_iff_minimises (a b : unitDisc) (S : Set unitDisc) (hb : b ∈ S) :
    discInfDist a S = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ↔
      ∀ c ∈ S, RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ) := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  change infDist a S = dist a b ↔ ∀ c ∈ S, dist a b ≤ dist a c
  constructor
  · intro h c hc
    rw [← h]
    exact infDist_le_dist_of_mem hc
  · intro h
    exact le_antisymm (infDist_le_dist_of_mem hb) ((le_infDist ⟨b, hb⟩).mpr h)

/-- The full translation action identifies the group-orbit infimum with
minimisation over one imaginary-coordinate level. -/
theorem discInfDist_orbit_eq_distance_iff_level_minimum
    (H : ClosedSubgroup DiscAut) (φ : unitDisc → ℂ) (hinj : Injective φ)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ v, φ (γ.val.val v) = φ v + (t : ℂ))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ v, φ (γ.val.val v) = φ v + (t : ℂ))
    (a b : unitDisc) :
    discInfDist a {v | ∃ γ : H, γ.val.val b = v} =
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ↔
      ∀ v : unitDisc, (φ v).im = (φ b).im →
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
          RiemannDynamics.hyperbolicDistDisk (a : ℂ) (v : ℂ) := by
  rw [discInfDist_eq_distance_iff_minimises a b _ (show ∃ γ : H, γ.val.val b = b from ⟨1, rfl⟩)]
  have hmem (v : unitDisc) : (∃ γ : H, γ.val.val b = v) ↔ (φ v).im = (φ b).im :=
    (imaginary_eq_iff_translation_orbit H φ hinj htrans hfull b v).symm.trans eq_comm
  simp only [mem_ofPred_eq, hmem]

/-- The limiting-orbit distance is attained precisely on a perpendicular
leaf in the parabolic boundary-Cayley model. -/
theorem boundaryCayley_orbit_infDist_eq_iff
    (H : ClosedSubgroup DiscAut) (p : Circle)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ v : unitDisc,
      boundaryCayley p (γ.val.val v) = boundaryCayley p v + (t : ℂ))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ v : unitDisc,
      boundaryCayley p (γ.val.val v) = boundaryCayley p v + (t : ℂ))
    (a b : unitDisc) :
    discInfDist a {v | ∃ γ : H, γ.val.val b = v} =
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ↔
      (boundaryCayley p a).re = (boundaryCayley p b).re := by
  have hi : Injective (fun v : unitDisc => boundaryCayley p v) := by
    intro v w he
    apply Subtype.ext
    simpa only [boundaryCayleyInv_boundaryCayley p v.property,
      boundaryCayleyInv_boundaryCayley p w.property] using congrArg (boundaryCayleyInv p) he
  rw [discInfDist_orbit_eq_distance_iff_level_minimum H _ hi htrans hfull a b]
  simpa only [boundaryHalfPlane, sub_zero, Complex.ofReal_zero, UpperHalfPlane.mk_im, UpperHalfPlane.mk_re] using
    boundaryHalfPlane_level_minimiser_iff p 0 a b

/-- The same limiting-orbit attainment criterion in the hyperbolic strip
model, using the actual boundaryStrip coordinate. -/
theorem boundaryStrip_orbit_infDist_eq_iff
    (H : ClosedSubgroup DiscAut) (p : Circle) (x : ℝ)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ v : unitDisc,
      boundaryStrip p x (γ.val.val v) = boundaryStrip p x v + (t : ℂ))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ v : unitDisc,
      boundaryStrip p x (γ.val.val v) = boundaryStrip p x v + (t : ℂ))
    (a b : unitDisc) :
    discInfDist a {v | ∃ γ : H, γ.val.val b = v} =
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ↔
      (boundaryStrip p x a).re = (boundaryStrip p x b).re := by
  have hi : Injective (fun v : unitDisc => boundaryStrip p x v) := by
    intro v w he
    apply Subtype.ext
    simpa only [boundaryStripInv_boundaryStrip p x v.property,
      boundaryStripInv_boundaryStrip p x w.property] using congrArg (boundaryStripInv p x) he
  rw [discInfDist_orbit_eq_distance_iff_level_minimum H _ hi htrans hfull a b]
  exact boundaryStrip_level_minimiser_iff p x a b

end MCWDClassification

