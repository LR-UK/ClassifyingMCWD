module
public import MCWDClassification.PreferredOrbitDistanceLimits
public import MCWDClassification.PreferredLocalLeafIdentity
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The chosen translation coordinate identifies each limit-group orbit
with its connected contracting leaf. -/
theorem TranslationModelData.orbit_eq_contracting_leaf
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H) (a : unitDisc) :
    {b : unitDisc | ∃ γ : H, γ.val.val a = b} =
      levelComponent (fun b : unitDisc => (D.coordinate b).im) a := by
  have hinj : Function.Injective (fun b : unitDisc => D.coordinate b) := by
    intro b c h
    apply Subtype.ext
    simpa only [D.left_inverse b b.property, D.left_inverse c c.property] using
      congrArg D.inverse h
  have hl := coordinate_levelComponent_eq_level D.domain D.convex D.coordinate D.inverse
    D.inverse_analytic.continuousOn D.mapsTo D.inverse_mapsTo D.left_inverse D.right_inverse
    Complex.imLm a
  change levelComponent (fun b : unitDisc => (D.coordinate b).im) a =
    {b : unitDisc | (D.coordinate b).im = (D.coordinate a).im} at hl
  rw [hl]
  ext b
  exact (imaginary_eq_iff_translation_orbit H (fun b : unitDisc => D.coordinate b)
    hinj D.action D.full a b).symm.trans eq_comm

/-- The distance limit in the preferred system is distance to the connected
limit leaf, using geometric convergence of covering fibres already proved. -/
theorem PreferredDiscLift.distanceLimit_eq_limit_leaf_distance
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : unitDisc → unitDisc)
    (hG : TendstoLocallyUniformly (fun n => liftedDiscIterate P.map 0 n) G atTop)
    (hzero : G discZero = discZero)
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H)
    (w : unitDisc) :
    F.orbitDistanceLimit ((P.cover 0).projection discZero) ((P.cover 0).projection w) =
      sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) ''
        levelComponent (fun b : unitDisc => (D.coordinate b).im) (G w)) := by
  rw [P.distanceLimit_eq_discInfDist_limitOrbit G hG H hgroups discZero w,
    hzero, D.orbit_eq_contracting_leaf]
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  change infDist discZero _ = _
  rw [infDist_eq_iInf, sInf_image']
  rfl

end MCWDClassification
