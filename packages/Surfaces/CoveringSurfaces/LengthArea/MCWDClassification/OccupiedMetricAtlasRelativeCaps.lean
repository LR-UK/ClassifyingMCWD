module
public import MCWDClassification.AhlforsUniformCapsRelativeArcs

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Bornology
open scoped ENNReal NNReal
namespace MCWDClassification

/-- The existing Ahlfors short-cap proof uses its actual uniform occupied
metric atlas. This version retains that geometric interface directly; every
closing cap and its exact relative open arc are constructed, not assumed. -/
theorem occupied_metric_atlas_uniform_euclidean_caps_with_relative_arc
    {U : Set ℂ} (hU : IsOpen U)
    (T : Finset (frontier U)) (K K' : NNReal)
    (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier U ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ U ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier U,∃ i ∈ T,ball z δ ⊆ V i) :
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

/-- Same original spherical normalization and same constructed relative cap. -/
theorem occupied_metric_atlas_uniform_spherical_caps_with_relative_arc
    {U : Set ℂ} (hU : IsOpen U) (hUb : IsBounded U)
    (T : Finset (frontier U)) (K K' : NNReal)
    (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier U ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ U ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier U,∃ i ∈ T,ball z δ ⊆ V i) :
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
    occupied_metric_atlas_uniform_euclidean_caps_with_relative_arc hU T K K' e V δ hK1 hKi1 hδ hcharts hcover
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
