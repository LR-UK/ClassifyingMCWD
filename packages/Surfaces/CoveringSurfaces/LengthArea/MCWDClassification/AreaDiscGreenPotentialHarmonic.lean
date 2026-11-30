module
public import MCWDClassification.DiscGreenNormalizedLogNeighborhood
public import MCWDClassification.BoundedHarmonicRadialUniqueness
public import RiemannDynamics.Uniformization.Perron.HarmonicTransfer

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function InnerProductSpace
open scoped ComplexConjugate Real
noncomputable section
namespace MCWDClassification

/-- The SAME explicit averaged Green potential is harmonic off the actual
omitted compact carrier. Local normalized logarithms are integrated using
the checked compact-parameter derivative theorem; their real integral is
identified with the actual Green-potential increment. -/
theorem compact_disc_green_potential_harmonicOnNhd
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1) :
    HarmonicOnNhd (fun z : ℂ => ∫ w in K,
      (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)) (ball 0 1 \ K) := by
  intro z₀ hz₀
  let L : ℂ → ℂ → ℂ := fun z w =>
    Complex.log ((1-conj w*z)/(1-conj w*z₀))-Complex.log ((z-w)/(z₀-w))
  let D : ℂ → ℂ → ℂ := fun z w =>
    ((1-conj w*z)/(1-conj w*z₀))⁻¹*((-conj w)/(1-conj w*z₀))-
      ((z-w)/(z₀-w))⁻¹*((1 : ℂ)/(z₀-w))
  obtain ⟨U,hU,hzU,hUdisc,hL,hD,hd,hre⟩ := disc_green_normalized_log_neighborhood
    hK hKdisc (mem_ball_zero_iff.mp hz₀.1) hz₀.2
  let F : ℂ → ℂ := fun z => ∫ w in K, L z w
  let u : ℂ → ℝ := fun z => ∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)
  have hF : DifferentiableOn ℂ F U := differentiableOn_compact_parameter_integral hK hU L D hL hD hd
  have hLint (z : ℂ) (hz : z ∈ U) : IntegrableOn (L z) K :=
    (hL.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw => ⟨hz,hw⟩)).integrableOn_compact hK
  have hRe (z : ℂ) (hz : z ∈ U) : (F z).re = u z-u z₀ := by
    calc
      (F z).re = ∫ w in K, (L z w).re := (Complex.reCLM.integral_comp_comm (hLint z hz)).symm
      _ = ∫ w in K, ((Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)-
          (Real.log ‖1-conj w*z₀‖-Real.log ‖z₀-w‖)) :=
        setIntegral_congr_fun hK.measurableSet (fun w hw => hre z hz w hw)
      _ = u z-u z₀ := integral_sub
        (integrableOn_compact_disc_green_kernel hK hKdisc (mem_ball_zero_iff.mp (hUdisc hz)).le)
        (integrableOn_compact_disc_green_kernel hK hKdisc (mem_ball_zero_iff.mp hz₀.1).le)
  have hFeq : u =ᶠ[𝓝 z₀] (fun z => u z₀+(F z).re) := by
    filter_upwards [hU.mem_nhds hzU] with z hz
    have hh := hRe z hz
    linarith
  have hharm : HarmonicAt (fun z => u z₀+(F z).re) z₀ :=
    (harmonicAt_const (u z₀)).add ((hF.analyticOnNhd hU z₀ hzU).harmonicAt_re)
  exact (harmonicAt_congr_nhds hFeq).mpr hharm

/-- The positive-area specialization of Tsuji's bounded harmonic potential
argument: an actual inner disc map cannot omit a compact positive-area
subset of the disc. The potential, boundedness, harmonicity and boundary
limits have all been proved from their explicit formulas. -/
theorem inner_disc_map_omitted_compact_has_area_zero
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1)
    (hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ v : ℂ,
      ‖v‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ)*circleMap 0 1 θ))
        radialApproach (𝓝 v))
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1)
    (havoid : ∀ z ∈ ball (0 : ℂ) 1, f z ∉ K) : volume K = 0 := by
  by_contra harea
  let u : ℂ → ℝ := fun z => ∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)
  obtain ⟨M,hM,hbound⟩ := compact_disc_green_potential_uniform_bound hK hKdisc
  have hu : HarmonicOnNhd (fun z => u (f z)) (ball 0 1) := by
    intro z hz
    exact RiemannDynamics.harmonicAt_comp_analyticAt
      (compact_disc_green_potential_harmonicOnNhd hK hKdisc (f z)
        ⟨mem_ball_zero_iff.mpr (hunit z hz),havoid z hz⟩)
      (hf.analyticOnNhd isOpen_ball z hz)
  have hb : ∀ z ∈ ball (0 : ℂ) 1, |u (f z)| ≤ M := by
    intro z hz
    obtain ⟨hl,hr⟩ := hbound (f z) (mem_ball_zero_iff.mpr (hunit z hz))
    exact abs_le.mpr ⟨(neg_nonpos.mpr hM).trans hl,hr⟩
  have hzero := bounded_harmonic_eq_zero_of_radial_zero_ae
    (fun z => u (f z)) hu M hM hb
    (compact_disc_green_potential_inner_radial_zero_ae hK hKdisc f hinner)
    0 (mem_ball_self zero_lt_one)
  have hpos := compact_disc_green_potential_pos_of_area_pos hK hKdisc harea
    (hunit 0 (mem_ball_self zero_lt_one)) (havoid 0 (mem_ball_self zero_lt_one))
  exact (ne_of_gt hpos) hzero

end MCWDClassification
