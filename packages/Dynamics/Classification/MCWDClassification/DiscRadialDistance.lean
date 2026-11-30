module
public import MCWDClassification.Sections.Section03

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Hyperbolic radial coordinate on the real diameter of the disc. -/
def discRadialCoordinate (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x))

/-- Lemma 3.1 expressed as the difference of radial coordinates. -/
theorem disc_distance_real_eq_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    RiemannDynamics.hyperbolicDistDisk (s : ℂ) (t : ℂ) =
      discRadialCoordinate t - discRadialCoordinate s := by
  have hs1 : s < 1 := hst.trans_lt ht
  have ht0 : 0 ≤ t := hs.trans hst
  rw [lemma_3_1 hs hst ht]
  unfold discRadialCoordinate
  have hinv : (1 - s) / (1 + s) = ((1 + s) / (1 - s))⁻¹ := by rw [inv_div]
  rw [hinv, Real.log_mul (by positivity) (by positivity), Real.log_inv]
  ring

/-- Moving along a complex radius has the same distances as moving along
the positive real radius, by the explicit disc metric formula. -/
theorem disc_distance_scalar_radius (b : ℂ) (s t : ℝ) :
    RiemannDynamics.hyperbolicDistDisk ((s : ℂ) * b) ((t : ℂ) * b) =
      RiemannDynamics.hyperbolicDistDisk ((s * ‖b‖ : ℝ) : ℂ) ((t * ‖b‖ : ℝ) : ℂ) := by
  have hn (x : ℝ) : ‖(x : ℂ) * b‖ = ‖((x * ‖b‖ : ℝ) : ℂ)‖ := by
    simp [ Complex.norm_real, Real.norm_eq_abs]
  have hd : ‖(s : ℂ) * b - (t : ℂ) * b‖ =
      ‖((s * ‖b‖ : ℝ) : ℂ) - ((t * ‖b‖ : ℝ) : ℂ)‖ := by
    rw [← sub_mul, ← Complex.ofReal_sub, hn (s - t)]
    congr 1
    push_cast
    ring
  unfold RiemannDynamics.hyperbolicDistDisk
  rw [hn s, hn t, hd]

/-- Radial coordinates preserve distance on the positive real diameter. -/
theorem disc_distance_real_eq_dist {s t : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    RiemannDynamics.hyperbolicDistDisk (s : ℂ) (t : ℂ) =
      dist (discRadialCoordinate s) (discRadialCoordinate t) := by
  rcases le_total s t with hst | hts
  · have hd := disc_distance_real_eq_sub hs hst ht1
    have hn := RiemannDynamics.hyperbolicDistDisk_nonneg (s : ℂ) (t : ℂ)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  · have hd := disc_distance_real_eq_sub ht hts hs1
    have hn := RiemannDynamics.hyperbolicDistDisk_nonneg (t : ℂ) (s : ℂ)
    rw [RiemannDynamics.hyperbolicDistDisk_comm (s : ℂ) (t : ℂ),
      Real.dist_eq, abs_of_nonneg (by linarith)]
    exact hd

end MCWDClassification

