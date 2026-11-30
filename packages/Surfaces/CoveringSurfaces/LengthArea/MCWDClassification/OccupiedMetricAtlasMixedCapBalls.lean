module
public import MCWDClassification.AhlforsMixedCapBalls
public import MCWDClassification.OccupiedMetricAtlasLoopFills
public import MCWDClassification.OccupiedMetricAtlasCapBalls
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Bornology
open scoped ENNReal NNReal BigOperators
namespace MCWDClassification
/-- Existing Ahlfors geometric proof with its derived occupied metric atlas retained directly. -/
theorem occupied_metric_atlas_uniform_mixed_cap_balls
    {U : Set ℂ} (hU : IsOpen U) (hbU : IsBounded U)
    (T : Finset (frontier U)) (K K' : NNReal)
    (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier U ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ U ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier U,∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ ε : ℝ,0 < ε ∧ ε ≤ 1 ∧ ∃ b : ℝ,0 < b ∧
      ∀ c : ActualRelativeCurve U,∀ L : ℝ,0 ≤ L → L < ε →
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (c.trace t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal L →
      ∃ C : Set ℂ,c.IsActualCapBoundary C ∧ TauCeti.IsJordanCurve C ∧
        U ∩ C = c.relativeCarrier ∧ ComplexApproximation.fill C \ C ⊆ U ∧
        ∃ p : ℂ,ComplexApproximation.fill C ⊆ closedBall p (b*L) := by
  obtain ⟨εl,hεl,al,hal,hloops⟩ := occupied_metric_atlas_uniform_spherical_loop_fills
    hU hbU T K K' e V δ hδ hcharts hcover
  obtain ⟨εc,hεc,ac,hac,hcuts⟩ := occupied_metric_atlas_uniform_spherical_cap_balls
    hU hbU T K K' e V δ hK1 hKi1 hδ hcharts hcover
  obtain ⟨M,hM,hbound⟩ := hbU.exists_pos_norm_le
  let k : ℝ := (1+M^2)/2
  have hk : 0 < k := by dsimp [k];positivity
  refine ⟨min 1 (min εl εc),by positivity,min_le_left _ _,k+ac,add_pos hk hac,?_⟩
  intro c L hL hshort hvar
  have hsmall : L < min εl εc := hshort.trans_le (min_le_right _ _)
  cases c with
  | loop γ hJordan hinside =>
    obtain ⟨hfill,_⟩ := hloops unitInterval γ univ 0 L (mem_univ _)
      (by simpa only [image_univ] using hinside) hL
      (hsmall.trans_le (min_le_left _ _)) hvar
    simp only [image_univ] at hfill
    have hnorm : ∀ t ∈ (univ : Set unitInterval),‖γ t‖ ≤ M :=
      fun t _ => hbound _ (hinside ⟨t,rfl⟩)
    have hEuclid : eVariationOn γ univ ≤ ENNReal.ofReal (k*L) := by
      have hh := (euclidean_variation_le_spherical_on_bounded_chart hM.le hnorm).trans
        (mul_le_mul' le_rfl hvar)
      simpa only [k,← ENNReal.ofReal_mul hk.le] using hh
    have hball : range γ ⊆ closedBall (γ 0) (k*L) := by
      rintro z ⟨t,rfl⟩
      have he := (eVariationOn.edist_le γ (mem_univ t) (mem_univ 0)).trans hEuclid
      rw [edist_dist] at he
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk.le hL)).mp he
    refine ⟨range γ,rfl,hJordan,inter_eq_right.mpr hinside,
      (fun _ hz => hfill hz.1),γ 0,?_⟩
    exact (fill_subset_closedBall_of_subset hball).trans (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hac.le) hL))
  | crosscut γ hp hq hinj hinside =>
    obtain ⟨e,hJordan,hfill,harc,hball⟩ := hcuts _ _ hp hq γ hinj hinside L hL
      (hsmall.trans_le (min_le_right _ _)) hvar
    refine ⟨chartCrosscutBoundary e γ,⟨e,rfl⟩,hJordan,harc,hfill,γ 0,?_⟩
    simpa only [γ.source] using hball.trans (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk.le) hL))

end MCWDClassification
