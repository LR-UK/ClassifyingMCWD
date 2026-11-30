module
public import MCWDClassification.InnerDiscZeroApproximation
public import FunctionTheory.Conformal.FiniteBlaschke

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- Every inner disc map has dense image in the disc. This is the
open-omitted-set specialization of Tsuji Lemma2: apply the bounded
logarithmic potential to the actual Blaschke transform at the target point.
It does not assert a.e. range, finite valence, or an exceptional-set bound. -/
theorem inner_disc_map_values_approximate_every_disc_point
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1)
    (hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ w : ℂ,
      ‖w‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ)*circleMap 0 1 θ)) radialApproach (𝓝 w))
    (a : ℂ) (ha : ‖a‖ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ z ∈ ball (0 : ℂ) 1, ‖f z-a‖ < δ := by
  let g : ℂ → ℂ := fun z => FunctionTheory.blaschkeFactor a (f z)
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1-conj a*f z ≠ 0 :=
    fun z hz => FunctionTheory.blaschke_denominator_ne_zero ha (hunit z hz).le
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    exact (hf.sub_const a).div ((hf.const_mul (conj a)).const_sub 1) hden
  have hgunit : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ < 1 :=
    fun z hz => FunctionTheory.norm_blaschkeFactor_lt_one ha (hunit z hz)
  have hginner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ w : ℂ,
      ‖w‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => g ((r : ℂ)*circleMap 0 1 θ)) radialApproach (𝓝 w) := by
    filter_upwards [hinner] with θ hθ
    obtain ⟨w, hw, hlim⟩ := hθ
    refine ⟨FunctionTheory.blaschkeFactor a w, FunctionTheory.norm_blaschkeFactor_eq_one ha hw, ?_⟩
    exact (hlim.sub_const a).div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim))
      (FunctionTheory.blaschke_denominator_ne_zero ha hw.le)
  obtain ⟨z, hz, hgz⟩ := inner_disc_map_has_values_arbitrarily_near_zero
    g hg hgunit hginner (δ/2) (by positivity)
  have hdpos : 0 < ‖1-conj a*f z‖ := norm_pos_iff.mpr (hden z hz)
  have hdle : ‖1-conj a*f z‖ ≤ 2 := by
    calc ‖1-conj a*f z‖ ≤ ‖(1 : ℂ)‖+‖conj a*f z‖ := norm_sub_le _ _
         _ = 1+‖a‖*‖f z‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
         _ ≤ 2 := by nlinarith [norm_nonneg a, norm_nonneg (f z), hunit z hz]
  have hh : ‖f z-a‖ < (δ/2)*‖1-conj a*f z‖ := by
    change ‖(f z-a)/(1-conj a*f z)‖ < δ/2 at hgz
    rw [norm_div] at hgz
    exact (div_lt_iff₀ hdpos).mp hgz
  exact ⟨z, hz, hh.trans_le (by nlinarith)⟩

/-- Topological dense-range form on the target disc, derived from actual
arbitrarily close image points. -/
theorem inner_disc_map_disc_subset_closure_image
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1)
    (hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ w : ℂ,
      ‖w‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ)*circleMap 0 1 θ)) radialApproach (𝓝 w)) :
    ball (0 : ℂ) 1 ⊆ closure (f '' ball 0 1) := by
  intro a ha
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨z, hz, hclose⟩ := inner_disc_map_values_approximate_every_disc_point
    f hf hunit hinner a (mem_ball_zero_iff.mp ha) δ hδ
  exact ⟨f z, ⟨z,hz,rfl⟩, by
    rw [dist_eq_norm, norm_sub_rev]
    exact hclose⟩

end MCWDClassification
