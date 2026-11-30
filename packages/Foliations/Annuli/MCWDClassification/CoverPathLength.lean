module
public import MCWDClassification.DiscMetric
public import MCWDClassification.PathVariation
public import MCWDClassification.InjectivityRadius

@[expose] public section
open Set Function
open scoped Manifold unitInterval ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Length measured in the hyperbolic metric of the disc. -/
def discPathLength {a b : unitDisc} (γ : Path a b) : ℝ≥0∞ :=
  letI : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  letI : PseudoEMetricSpace unitDisc := PseudoMetricSpace.toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace unitDisc := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  eVariationOn γ univ

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Universal covering projection preserves the length of every continuous path.
This is the length-preservation step in the loop proof of Lemma 2.11. -/
theorem hyperbolicPathLength_map (p : DiscCover M) {a b : unitDisc} (γ : Path a b) :
    hyperbolicPathLength p (γ.map p.continuous) = discPathLength γ := by
  let := coverMetricSpace p
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  let : PseudoEMetricSpace unitDisc := PseudoMetricSpace.toPseudoEMetricSpace
  let : WeakPseudoEMetricSpace unitDisc := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  change eVariationOn (fun t : I => p.projection (γ t)) univ = eVariationOn γ univ
  apply variation_eq_of_locally_pairwise_edist_eq
  intro t
  obtain ⟨r, hr, heq⟩ := exists_covering_isometry_radius p (γ t)
  let U : Set I := {s | RiemannDynamics.hyperbolicDistDisk (γ t : ℂ) (γ s : ℂ) < r}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_lt ((disc_distance_continuous (γ t)).comp γ.continuous) continuous_const
  · change RiemannDynamics.hyperbolicDistDisk (γ t : ℂ) (γ t : ℂ) < r
    simpa only [RiemannDynamics.hyperbolicDistDisk_self] using hr
  · intro x hx y hy
    rw [edist_dist, edist_dist]
    congr 1
    change coverDistance p (p.projection (γ x)) (p.projection (γ y)) = _
    exact heq (γ x) (γ y) hx hy

end MCWDClassification

