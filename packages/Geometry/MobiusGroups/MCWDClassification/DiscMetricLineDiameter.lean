module
public import MCWDClassification.DiscMetricLineSurjectivity
public import MCWDClassification.PreservedDiameterImages

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A nonzero complex direction determines a rotated real diameter. -/
theorem real_span_disc_rotated_diameter (w : ℂ) (hw : w ≠ 0) :
    ∃ r : DiscAut, ∀ z : unitDisc,
      (∃ s : ℝ, (z : ℂ) = (s : ℂ) * w) ↔ z ∈ r.val '' discRealDiameter := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hnC : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  let a : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [ Complex.norm_real, hn])⟩
  refine ⟨circleDiscAut a, ?_⟩
  intro z
  constructor
  · rintro ⟨s, hs⟩
    let u : ℝ := s * ‖w‖
    have hx : (a : ℂ) * (u : ℂ) = (z : ℂ) := by
      rw [hs]
      dsimp [a, u]
      push_cast
      field_simp
    have hnorm : ‖(u : ℂ)‖ = ‖(z : ℂ)‖ := by
      rw [← hx, norm_mul, Circle.norm_coe, one_mul]
    have hu : (u : ℂ) ∈ unitDisc := by
      change (u : ℂ) ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, hnorm]
      exact mem_ball_zero_iff.mp z.property
    have hui : u ∈ Ioo (-1 : ℝ) 1 := by
      apply abs_lt.mp
      simpa using mem_ball_zero_iff.mp hu
    refine ⟨⟨u, hu⟩, ⟨u, hui, rfl⟩, Subtype.ext ?_⟩
    exact hx
  · rintro ⟨v, ⟨t, ht, hvt⟩, hvz⟩
    refine ⟨t / ‖w‖, ?_⟩
    have hz := congrArg (fun x : unitDisc => (x : ℂ)) hvz
    change (a : ℂ) * (v : ℂ) = (z : ℂ) at hz
    rw [← hz, hvt]
    dsimp [a]
    push_cast
    ring

/-- Complete metric lines based at zero are exactly rotated diameters. -/
theorem disc_metric_line_through_zero_range (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) : ∃ r : DiscAut, Set.range g = r.val '' discRealDiameter := by
  have h1 : (g 1 : ℂ) ≠ 0 := by
    intro h1
    have h := hg 1 0
    rw [h1, hzero, RiemannDynamics.hyperbolicDistDisk_self] at h
    norm_num [Real.dist_eq] at h
  obtain ⟨r, hr⟩ := real_span_disc_rotated_diameter (g 1) h1
  refine ⟨r, ?_⟩
  ext z
  rw [← hr z]
  constructor
  · rintro ⟨t, rfl⟩
    exact disc_line_real_multiples g hg hzero t
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := disc_line_scalar_surjective g hg hzero s (hs ▸ z.property)
    exact ⟨t, Subtype.ext (ht.trans hs.symm)⟩

end MCWDClassification
