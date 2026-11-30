module
public import MCWDClassification.CoverMetric
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A closed surface ball is the image of a closed disc ball about any lift
of its centre. The nearest-lift theorem supplies the reverse inclusion. -/
theorem coverClosedBall_eq_image (p : DiscCover M) (a : unitDisc) (r : ℝ) :
    {y | coverDistance p (p.projection a) y ≤ r} =
      p.projection '' {b : unitDisc | RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ r} := by
  ext y
  constructor
  · intro hy
    obtain ⟨b, hb, hd⟩ := exists_minimising_lift p a y
    exact ⟨b, by simpa only [Set.mem_ofPred_eq, hd] using hy, hb⟩
  · rintro ⟨b, hb, rfl⟩
    exact (coverDistance_le p a b).trans hb

/-- Closed hyperbolic balls on the surface are compact in its original topology. -/
theorem coverClosedBall_isCompact (p : DiscCover M) (x : M) (r : ℝ) :
    IsCompact {y | coverDistance p x y ≤ r} := by
  obtain ⟨a, rfl⟩ := p.surjective x
  rw [coverClosedBall_eq_image]
  exact (disc_sublevel_isCompact a r).image p.continuous

/-- Properness of the constructed hyperbolic metric. Kept explicit rather than
registered as a competing global metric instance. -/
theorem coverMetricSpace_proper (p : DiscCover M) :
    @ProperSpace M (coverMetricSpace p).toPseudoMetricSpace := by
  let := coverMetricSpace p
  refine ⟨fun x r => ?_⟩
  change IsCompact {y | coverDistance p y x ≤ r}
  simpa only [coverDistance_comm p] using coverClosedBall_isCompact p x r

/-- The hyperbolic covering metric is complete, as required by the geometric
background of the paper. Its topology remains the original surface topology. -/
theorem coverMetricSpace_complete (p : DiscCover M) :
    @CompleteSpace M (coverMetricSpace p).toUniformSpace := by
  let := coverMetricSpace p
  let : ProperSpace M := coverMetricSpace_proper p
  infer_instance

end MCWDClassification
