module
public import MCWDClassification.AhlforsLocalCurveArea
public import MCWDClassification.SphericalCurveSpeed
public import MCWDClassification.BoundedSphericalTargetArea

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- On a fixed bounded plane chart, the genuine unit-sphere chordal metric
controls Euclidean distance with a constant depending only on that chart. -/
theorem euclidean_dist_le_stereo_dist_on_bounded_chart {z w : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    dist z w ≤ ((1+M^2)/2) *
      dist (NoWanderingDomains.stereoEmbed (z : OnePoint ℂ))
        (NoWanderingDomains.stereoEmbed (w : OnePoint ℂ)) := by
  let S : ℂ → EuclideanSpace ℝ (Fin 3) := fun x =>
    NoWanderingDomains.stereoEmbed (x : OnePoint ℂ)
  have hchord : dist (S z) (S w) = 2 * dist z w /
      (Real.sqrt (1+‖z‖^2) * Real.sqrt (1+‖w‖^2)) := by
    rw [NoWanderingDomains.dist_stereoEmbed_eq_sphericalDist]
    change 2 * ‖z-w‖ / (Real.sqrt (1+‖z‖^2) * Real.sqrt (1+‖w‖^2)) = _
    rw [dist_eq_norm]
  have hzs : ‖z‖^2 ≤ M^2 := (sq_le_sq₀ (norm_nonneg _) hM).mpr hz
  have hws : ‖w‖^2 ≤ M^2 := (sq_le_sq₀ (norm_nonneg _) hM).mpr hw
  have h1 : Real.sqrt (1+‖z‖^2) ≤ Real.sqrt (1+M^2) :=
    Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (1+‖w‖^2) ≤ Real.sqrt (1+M^2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hp : Real.sqrt (1+‖z‖^2) * Real.sqrt (1+‖w‖^2) ≤ 1+M^2 := by
    have hh := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simpa only [← pow_two,Real.sq_sqrt (by positivity : 0 ≤ 1+M^2)] using hh
  have hpos : 0 < Real.sqrt (1+‖z‖^2) * Real.sqrt (1+‖w‖^2) := by positivity
  have heq : dist (S z) (S w) *
      (Real.sqrt (1+‖z‖^2) * Real.sqrt (1+‖w‖^2)) = 2 * dist z w := by
    rw [hchord]
    exact div_mul_cancel₀ _ hpos.ne'
  change dist z w ≤ ((1+M^2)/2) * dist (S z) (S w)
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ dist (S z) (S w) from dist_nonneg)]

/-- Parameterized Euclidean variation is bounded by actual spherical
variation on a fixed bounded chart. This keeps every traversal, including
repeated or reversed traversals; it does not replace length by image measure. -/
theorem euclidean_variation_le_spherical_on_bounded_chart
    {α : Type*} [LinearOrder α] {γ : α → ℂ} {s : Set α} {M : ℝ}
    (hM : 0 ≤ M) (hγ : ∀ t ∈ s, ‖γ t‖ ≤ M) :
    eVariationOn γ s ≤ ENNReal.ofReal ((1+M^2)/2) *
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) s := by
  apply iSup_le _
  rintro ⟨n,⟨u,hu,hus⟩⟩
  calc
    (∑ i ∈ Finset.range n, edist (γ (u (i+1))) (γ (u i))) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal ((1+M^2)/2) *
          edist (NoWanderingDomains.stereoEmbed (γ (u (i+1)) : OnePoint ℂ))
            (NoWanderingDomains.stereoEmbed (γ (u i) : OnePoint ℂ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist,edist_dist,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (euclidean_dist_le_stereo_dist_on_bounded_chart hM (hγ _ (hus _)) (hγ _ (hus _)))
    _ = ENNReal.ofReal ((1+M^2)/2) *
        ∑ i ∈ Finset.range n,
          edist (NoWanderingDomains.stereoEmbed (γ (u (i+1)) : OnePoint ℂ))
            (NoWanderingDomains.stereoEmbed (γ (u i) : OnePoint ℂ)) := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((1+M^2)/2) *
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) s :=
      mul_le_mul' le_rfl (eVariationOn.sum_le (f := fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) (n := n) hu hus)

/-- Area in the same unit-sphere chart is bounded by four times planar area.
No measurability premise on the set is necessary for this upper bound. -/
theorem spherical_chart_area_le_four_volume (A : Set ℂ) :
    (∫⁻ z in A, ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤ 4 * volume A := by
  calc
    (∫⁻ z in A, ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤ ∫⁻ _z in A, (4 : ℝ≥0∞) :=
      lintegral_mono (fun z => (unit_spherical_plane_density_pos_le_four z).2)
    _ = 4 * volume A := by simp

/-- Ahlfors's local linear filled-curve bound, now for actual spherical area
and actual spherical variation, uniformly on a fixed bounded chart and fixed
length scale. Relative boundary doubling/global separation remain separate. -/
theorem spherical_filled_curve_area_linear_bound
    {γ : ℝ → ℂ} {s : Set ℝ} {a M L d : ℝ}
    (ha : a ∈ s) (hM : 0 ≤ M) (hγ : ∀ t ∈ s, ‖γ t‖ ≤ M)
    (hL : 0 ≤ L) (hLd : L ≤ d)
    (hvar : eVariationOn
      (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) s ≤ ENNReal.ofReal L) :
    (∫⁻ z in ComplexApproximation.fill (γ '' s), ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
      4 * ENNReal.ofReal ((((1+M^2)/2)^2)*d*L) * NNReal.pi := by
  let c : ℝ := (1+M^2)/2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv : eVariationOn γ s ≤ ENNReal.ofReal (c*L) := by
    have hh := (euclidean_variation_le_spherical_on_bounded_chart hM hγ).trans
      (mul_le_mul' le_rfl hvar)
    simpa only [c,← ENNReal.ofReal_mul hc] using hh
  have harea := filled_curve_area_linear_bound ha (mul_nonneg hc hL)
    (mul_le_mul_of_nonneg_left hLd hc) hv
  have halg : (c*d)*(c*L) = c^2*d*L := by ring
  rw [halg] at harea
  exact (spherical_chart_area_le_four_volume _).trans
    (by simpa only [mul_assoc] using mul_le_mul' (le_rfl : (4 : ℝ≥0∞) ≤ 4) harea)
end MCWDClassification
