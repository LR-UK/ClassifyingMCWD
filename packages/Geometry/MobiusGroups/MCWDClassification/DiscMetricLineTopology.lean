module
public import MCWDClassification.DiscMetricLineContainment
public import MCWDClassification.DiscMetric
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section
open Set Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A hyperbolic distance-preserving real parametrisation is a closed embedding
for the usual disc topology. Completeness is required only for the real domain. -/
theorem disc_line_isClosedEmbedding (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t) :
    IsClosedEmbedding g := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  let : EMetricSpace unitDisc := MetricSpace.toEMetricSpace
  let : PseudoEMetricSpace unitDisc := PseudoMetricSpace.toPseudoEMetricSpace
  let : WeakPseudoEMetricSpace unitDisc := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  have hi : Isometry g := Isometry.of_dist_eq hg
  exact hi.isClosedEmbedding

/-- The usual-topology continuity needed for real-coordinate intermediate values. -/
theorem disc_line_continuous (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t) :
    Continuous g := (disc_line_isClosedEmbedding g hg).continuous

/-- The scalar coordinate along the line determined by g(1). -/
def discLineCoordinate (g : ℝ → unitDisc) (t : ℝ) : ℝ :=
  ((g t : ℂ) / (g 1 : ℂ)).re

theorem discLineCoordinate_continuous (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t) :
    Continuous (discLineCoordinate g) := by
  exact Complex.continuous_re.comp
    ((continuous_subtype_val.comp (disc_line_continuous g hg)).div_const (g 1 : ℂ))

/-- The continuous scalar coordinate reconstructs the metric line. -/
theorem discLineCoordinate_spec (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) (t : ℝ) :
    (g t : ℂ) = (discLineCoordinate g t : ℂ) * (g 1 : ℂ) := by
  have h1 : (g 1 : ℂ) ≠ 0 := by
    intro h1
    have h := hg 1 0
    rw [h1, hzero, RiemannDynamics.hyperbolicDistDisk_self] at h
    norm_num [Real.dist_eq] at h
  obtain ⟨s, hs⟩ := disc_line_real_multiples g hg hzero t
  have hcoord : discLineCoordinate g t = s := by
    unfold discLineCoordinate
    rw [hs, mul_div_cancel_right₀ _ h1]
    simp
  rw [hcoord]
  exact hs

/-- The real coordinate remains injective, because the metric parametrisation is. -/
theorem discLineCoordinate_injective (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) : Function.Injective (discLineCoordinate g) := by
  intro s t h
  apply (disc_line_isClosedEmbedding g hg).injective
  apply Subtype.ext
  rw [discLineCoordinate_spec g hg hzero s, discLineCoordinate_spec g hg hzero t, h]

end MCWDClassification
