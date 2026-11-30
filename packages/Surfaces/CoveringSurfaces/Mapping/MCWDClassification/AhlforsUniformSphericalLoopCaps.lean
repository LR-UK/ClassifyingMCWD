module
public import MCWDClassification.AhlforsSmallLoopLocation
public import MCWDClassification.AhlforsSphericalChartMetric

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Bornology
open scoped ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Actual short interior loop filling and spherical area, with constants
chosen from the fixed polygonal target before the loop. The theorem works
for any nonempty parameterized curve; in particular it does not need to
assume Jordan filling location for the actual Jordan loops used later. -/
theorem finite_jordan_polygon_uniform_spherical_loop_fills
    {U : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U) (hbU : IsBounded U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ A : ℝ,0 < A ∧
      ∀ (α : Type) [LinearOrder α] (γ : α → ℂ) (T : Set α) (a : α) (L : ℝ),
      a ∈ T → γ '' T ⊆ U →
      0 ≤ L → L < ε →
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) T ≤
        ENNReal.ofReal L →
      ComplexApproximation.fill (γ '' T) ⊆ U ∧
        (∫⁻ z in ComplexApproximation.fill (γ '' T),ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (A*L) * NNReal.pi) := by
  obtain ⟨ρ,hρ,hfills⟩ := finite_jordan_polygon_uniform_small_fills
    hU hcU hbU s hJ hdis hfront hpoly
  obtain ⟨M,hM,hbound⟩ := hbU.exists_pos_norm_le
  let c : ℝ := (1+M^2)/2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨min 1 (ρ/c),by positivity,c^2,sq_pos_of_pos hc,?_⟩
  intro α inst γ T a L ha hγU hL hshort hvar
  have hnorm : ∀ t ∈ T,‖γ t‖ ≤ M := fun t ht => hbound _ (hγU ⟨t,ht,rfl⟩)
  have hEuclid : eVariationOn γ T ≤ ENNReal.ofReal (c*L) := by
    have hh := (euclidean_variation_le_spherical_on_bounded_chart hM.le hnorm).trans
      (mul_le_mul' le_rfl hvar)
    simpa only [c,← ENNReal.ofReal_mul hc.le] using hh
  have hL1 : L ≤ 1 := (hshort.trans_le (min_le_left _ _)).le
  have hsmall : c*L < ρ := by
    have hh := (lt_div_iff₀ hc).mp (hshort.trans_le (min_le_right _ _))
    nlinarith
  have hcurveball : γ '' T ⊆ closedBall (γ a) (c*L) := by
    rintro z ⟨t,ht,rfl⟩
    have he := (eVariationOn.edist_le γ ht ha).trans hEuclid
    rw [edist_dist] at he
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le hL)).mp he
  have hfillball := fill_subset_closedBall_of_subset hcurveball
  refine ⟨hfills (γ '' T) (γ a) (c*L) hγU ⟨a,ha,rfl⟩ hsmall hcurveball,?_⟩
  have hsq : ENNReal.ofReal (c*L)^2 ≤ ENNReal.ofReal (c^2*L) := by
    rw [← ENNReal.ofReal_pow (mul_nonneg hc.le hL)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 hL) (sq_nonneg c)
    nlinarith
  calc
    _ ≤ 4 * volume (ComplexApproximation.fill (γ '' T)) := spherical_chart_area_le_four_volume _
    _ ≤ 4 * (ENNReal.ofReal (c*L)^2 * NNReal.pi) :=
      mul_le_mul' le_rfl ((measure_mono hfillball).trans_eq (Complex.volume_closedBall (γ a) (c*L)))
    _ ≤ 4 * (ENNReal.ofReal (c^2*L) * NNReal.pi) := mul_le_mul' le_rfl (mul_le_mul' hsq le_rfl)

end MCWDClassification
