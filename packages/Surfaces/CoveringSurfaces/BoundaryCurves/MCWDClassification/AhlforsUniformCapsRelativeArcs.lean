module
public import MCWDClassification.AhlforsUniformSphericalPolygonalCaps
public import MCWDClassification.AhlforsChartCapRemoval

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Bornology
open scoped ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Retain the actual relative open arc from the SAME finite atlas selection
and target-dependent constants used by the frozen uniform cap construction. -/
theorem finite_jordan_polygon_uniform_euclidean_caps_with_relative_arc
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ A : ℝ,0 < A ∧
      ∀ (p q : ℂ),p ∈ frontier U → q ∈ frontier U →
      ∀ γ : Path p q,Function.Injective γ →
      (∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U) →
      ∀ L : ℝ,0 ≤ L → L < ε → eVariationOn γ univ ≤ ENNReal.ofReal L →
      ∃ e : ℂ ≃ₜ ℂ,TauCeti.IsJordanCurve (chartCrosscutBoundary e γ) ∧
        ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U ∧
        U ∩ chartCrosscutBoundary e γ = γ '' Ioo (0:unitInterval) 1 ∧
        (∫⁻ z in ComplexApproximation.fill (chartCrosscutBoundary e γ),
          ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (A*L) * NNReal.pi) := by
  obtain ⟨T,K,K',e,V,δ,hK1,hKi1,hδ,hcharts,hcover⟩ :=
    finite_jordan_polygon_exists_uniform_metric_atlas hU hUc s hJ hdis hfront hpoly
  have hKreal : 1 ≤ (K:ℝ) := by exact_mod_cast hK1
  have hKireal : 1 ≤ (K':ℝ) := by exact_mod_cast hKi1
  have hprod : 0 < 2*(K:ℝ)*(K':ℝ) := by positivity
  have hAB : 1 ≤ (K':ℝ)*(K:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hKreal) (sub_nonneg.mpr hKireal)]
  refine ⟨min 1 (δ/(2*(K:ℝ)*(K':ℝ))),by positivity,
    ((K':ℝ)*(K:ℝ))^2,by positivity,?_⟩
  intro p q hp hq γ hγ hγU L hL hshort hvar
  have hL1 : L ≤ 1 := (lt_of_lt_of_le hshort (min_le_left _ _)).le
  have hLdiv : L < δ/(2*(K:ℝ)*(K':ℝ)) :=
    lt_of_lt_of_le hshort (min_le_right _ _)
  have htwice : (2*(K:ℝ)*(K':ℝ))*L < δ := by
    have hh := (lt_div_iff₀ hprod).mp hLdiv
    nlinarith
  have hsmall : (K':ℝ)*((K:ℝ)*L) < δ := by
    nlinarith [mul_nonneg (show 0 ≤ (K':ℝ)*(K:ℝ) by positivity) hL]
  have hLδ : L < δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAB) hL]
  obtain ⟨i,hi,hball⟩ := hcover p hp
  obtain ⟨hKe,hKie,_,haxis,hside⟩ := hcharts i hi
  obtain ⟨hj,hcap,harea⟩ := short_crosscut_cap_in_metric_window hKe hKie haxis hside
    hp hq hγ hγU hL hL1 hLδ hvar hball hsmall
  have hrange := path_range_subset_of_variation_ball hL hLδ hvar hball
  have hchord := chartCrosscut_closing_chord_subset_frontier hKie
    (mul_nonneg K.coe_nonneg hL) (mapped_path_variation_le_of_lipschitz hKe hvar)
    ((haxis p (hrange ⟨0,γ.source⟩)).mp hp)
    ((haxis q (hrange ⟨1,γ.target⟩)).mp hq) hsmall hball haxis
  exact ⟨e i,hj,hcap,domain_inter_chartCrosscutBoundary_eq_open_arc hU hp hq hγU hchord,harea⟩


/-- Same spherical cap and length factory, retaining its actual relative boundary. -/
theorem finite_jordan_polygon_uniform_spherical_caps_with_relative_arc
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hUb : IsBounded U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ A : ℝ,0 < A ∧
      ∀ (p q : ℂ),p ∈ frontier U → q ∈ frontier U →
      ∀ γ : Path p q,Function.Injective γ →
      (∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U) →
      ∀ L : ℝ,0 ≤ L → L < ε →
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal L →
      ∃ e : ℂ ≃ₜ ℂ,TauCeti.IsJordanCurve (chartCrosscutBoundary e γ) ∧
        ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U ∧
        U ∩ chartCrosscutBoundary e γ = γ '' Ioo (0:unitInterval) 1 ∧
        (∫⁻ z in ComplexApproximation.fill (chartCrosscutBoundary e γ),
          ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (A*L) * NNReal.pi) := by
  obtain ⟨ε,hε,A,hA,hcaps⟩ :=
    finite_jordan_polygon_uniform_euclidean_caps_with_relative_arc hU hUc s hJ hdis hfront hpoly
  obtain ⟨M,hM,hbound⟩ := hUb.closure.exists_pos_norm_le
  let c : ℝ := (1+M^2)/2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨ε/c,div_pos hε hc,A*c,mul_pos hA hc,?_⟩
  intro p q hp hq γ hγ hγU L hL hshort hvar
  have hnorm : ∀ t ∈ (univ : Set unitInterval),‖γ t‖ ≤ M := by
    intro t _
    exact hbound _ (crosscut_range_subset_closure hp hq hγU ⟨t,rfl⟩)
  have hEuclid : eVariationOn γ univ ≤ ENNReal.ofReal (c*L) := by
    have hh := (euclidean_variation_le_spherical_on_bounded_chart hM.le hnorm).trans
      (mul_le_mul' le_rfl hvar)
    simpa only [c,← ENNReal.ofReal_mul hc.le] using hh
  have hsmall : c*L < ε := by
    have := (lt_div_iff₀ hc).mp hshort
    nlinarith
  obtain ⟨e,hJordan,hinside,harc,harea⟩ := hcaps p q hp hq γ hγ hγU (c*L)
    (mul_nonneg hc.le hL) hsmall hEuclid
  refine ⟨e,hJordan,hinside,harc,?_⟩
  simpa only [mul_assoc] using harea


end MCWDClassification
