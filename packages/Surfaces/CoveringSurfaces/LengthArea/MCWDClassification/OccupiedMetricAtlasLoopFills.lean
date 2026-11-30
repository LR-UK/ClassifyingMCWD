module
public import MCWDClassification.AhlforsUniformSphericalLoopCaps
public import MCWDClassification.OccupiedMetricAtlasRelativeCaps
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Bornology
open scoped ENNReal NNReal BigOperators
namespace MCWDClassification
/-- Existing Ahlfors geometric proof with its derived occupied metric atlas retained directly. -/
theorem occupied_metric_atlas_uniform_small_fills
    {U : Set ℂ} (hU : IsOpen U) (hbU : IsBounded U)
    (T : Finset (frontier U)) (K K' : NNReal)
    (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ)
    (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier U ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ U ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier U,∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ ρ : ℝ,0 < ρ ∧ ∀ (C : Set ℂ) (p : ℂ) (L : ℝ),
      C ⊆ U → p ∈ C → L < ρ → C ⊆ closedBall p L →
      ComplexApproximation.fill C ⊆ U := by
  classical
  let W : Option ↥T → Set ℂ := fun i => match i with
    | none => U
    | some i => V i.val
  have hW : ∀ i,IsOpen (W i) := by
    intro i
    cases i with
    | none => exact hU
    | some i => exact (hcharts i.val i.property).2.2.1
  have hWcover : closure U ⊆ ⋃ i,W i := by
    intro p hp
    by_cases hpU : p ∈ U
    · exact mem_iUnion.mpr ⟨none,hpU⟩
    have hpF : p ∈ frontier U := ⟨hp,by simpa only [hU.interior_eq] using hpU⟩
    obtain ⟨i,hi,hball⟩ := hcover p hpF
    exact mem_iUnion.mpr ⟨some ⟨i,hi⟩,hball (mem_ball_self hδ)⟩
  obtain ⟨ρ,hρ,hρcover⟩ := lebesgue_number_lemma_of_metric hbU.isCompact_closure hW hWcover
  refine ⟨ρ,hρ,?_⟩
  intro C p L hCU hpC hL hball
  obtain ⟨i,hi⟩ := hρcover p (subset_closure (hCU hpC))
  have hfillW : ComplexApproximation.fill C ⊆ W i := by
    intro z hz
    exact hi (mem_ball.mpr ((mem_closedBall.mp
      (fill_subset_closedBall_of_subset hball hz)).trans_lt hL))
  cases i with
  | none => exact hfillW
  | some i =>
    exact filled_curve_subset_domain_in_occupied_window (e i.val) hCU hfillW
      (hcharts i.val i.property).2.2.2.2

/-- Existing Ahlfors geometric proof with its derived occupied metric atlas retained directly. -/
theorem occupied_metric_atlas_uniform_spherical_loop_fills
    {U : Set ℂ} (hU : IsOpen U) (hbU : IsBounded U)
    (T : Finset (frontier U)) (K K' : NNReal)
    (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ)
    (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier U ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ U ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier U,∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ ε : ℝ,0 < ε ∧ ∃ A : ℝ,0 < A ∧
      ∀ (α : Type) [LinearOrder α] (γ : α → ℂ) (T : Set α) (a : α) (L : ℝ),
      a ∈ T → γ '' T ⊆ U →
      0 ≤ L → L < ε →
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) T ≤
        ENNReal.ofReal L →
      ComplexApproximation.fill (γ '' T) ⊆ U ∧
        (∫⁻ z in ComplexApproximation.fill (γ '' T),ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (A*L) * NNReal.pi) := by
  obtain ⟨ρ,hρ,hfills⟩ := occupied_metric_atlas_uniform_small_fills
    hU hbU T K K' e V δ hδ hcharts hcover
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
