module
public import MCWDClassification.DiscMetricLineTopology
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

theorem discLineCoordinate_zero (g : ℝ → unitDisc) (hzero : (g 0 : ℂ) = 0) :
    discLineCoordinate g 0 = 0 := by simp [discLineCoordinate, hzero]

theorem discLineCoordinate_one (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) : discLineCoordinate g 1 = 1 := by
  have h1 : (g 1 : ℂ) ≠ 0 := by
    intro h1
    have h := hg 1 0
    rw [h1, hzero, RiemannDynamics.hyperbolicDistDisk_self] at h
    norm_num [Real.dist_eq] at h
  simp [discLineCoordinate, h1]

/-- The orientation is fixed by coordinate values zero and one, so the
continuous injective coordinate increases rather than decreases. -/
theorem discLineCoordinate_strictMono (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) : StrictMono (discLineCoordinate g) := by
  rcases (discLineCoordinate_continuous g hg).strictMono_of_inj
    (discLineCoordinate_injective g hg hzero) with hm | ha
  · exact hm
  · have h := ha (by norm_num : (0 : ℝ) < 1)
    rw [discLineCoordinate_zero g hzero, discLineCoordinate_one g hg hzero] at h
    norm_num at h

/-- Parameter sign agrees with the scalar coordinate sign. -/
theorem discLineCoordinate_nonneg_iff (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) (t : ℝ) : 0 ≤ discLineCoordinate g t ↔ 0 ≤ t := by
  simpa only [discLineCoordinate_zero g hzero] using
    ((discLineCoordinate_strictMono g hg hzero).le_iff_le :
      discLineCoordinate g 0 ≤ discLineCoordinate g t ↔ (0 : ℝ) ≤ t)

end MCWDClassification
