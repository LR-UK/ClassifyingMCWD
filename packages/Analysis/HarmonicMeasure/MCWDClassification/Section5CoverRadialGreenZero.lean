module
public import MCWDClassification.Section5CoverGreenSeries
public import MCWDClassification.Section5BlaschkeInner
public import MCWDClassification.Section5DiscFatouAdapters
public import MCWDClassification.CoverRadialGreenEnds
public import RiemannDynamics.Uniformization.Perron.Myrberg.Transfer

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- A canonical product vanishes at every one of its prescribed zeros. -/
theorem normalizedBlaschkeProduct_eq_zero_at_factor {ι : Type*} (a : ι → ℂ) (i : ι) :
    normalizedBlaschkeProduct a (a i) = 0 := by
  apply tprod_of_exists_eq_zero
  refine ⟨i, ?_⟩
  simp [normalizedBlaschkeFactor, FunctionTheory.blaschkeFactor]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]

/-- The actual continuous filled Green truncation vanishes along almost every
radius of the specified universal covering. Its scalar radial-limit conclusion
is proved, not assumed. The pole is chosen away from the projected centre. -/
theorem DiscCover.ae_radial_truncatedGreen_zero (p : DiscCover M) {q : M}
    (hG : HasGreenFunction q) (hc : p.projection discZero ≠ q) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r => truncatedGreenPotential q
        (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r)))
      radialApproach (𝓝 0) := by
  let a : {a : unitDisc // p.projection a = q} → ℂ := fun a => (a.val : ℂ)
  have ha : ∀ i, ‖a i‖ < 1 := fun i => mem_ball_zero_iff.mp i.val.property
  have hb := MCWDClassification.DiscCover.green_fibre_blaschke_condition p hG hc
  filter_upwards [normalizedBlaschkeProduct_unimodular_radial_limits_ae ha hb.2 hb.1]
    with θ hθ
  obtain ⟨w, hn, hw⟩ := hθ
  have hne : w ≠ 0 := by intro h; simp [h] at hn
  have hB := hw.comp tendsto_radius_coe_nhdsLT_one
  have hBnz : ∀ᶠ r : Ico (0 : ℝ) 1 in radialApproach,
      normalizedBlaschkeProduct a ((r : ℂ) * circleMap 0 1 θ) ≠ 0 :=
    hB.eventually (isOpen_compl_singleton.mem_nhds hne)
  have hnz : ‖w‖ ≠ 0 := by rw [hn]; norm_num
  have hlog := ((Real.continuousAt_log hnz).tendsto.comp hB.norm).neg
  have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hlog
  have hmin' : Tendsto
      (fun r : Ico (0 : ℝ) 1 => min 1
        (-Real.log ‖normalizedBlaschkeProduct a ((r : ℂ) * circleMap 0 1 θ)‖))
      radialApproach (𝓝 0) := by
    simpa only [hn, Real.log_one, neg_zero, min_eq_right zero_le_one, Function.comp_def] using hmin
  apply hmin'.congr'
  filter_upwards [hBnz] with r hr
  let z := discRadiusPoint (circleMap 0 1 θ) (by simp) r
  have hz : p.projection z ≠ q := by
    intro heq
    have hzero := normalizedBlaschkeProduct_eq_zero_at_factor a (⟨z, heq⟩ : {a // p.projection a = q})
    exact hr hzero
  symm
  rw [truncatedGreenPotential, ite_eq_right hz,
    MCWDClassification.DiscCover.greenEnvelope_eq_negLog_product p hG hc hz]
  rfl

/-- Positive boundary supplies a.e. radial ends for every universal disc cover.
The pole may be changed using the existing pole-independence theorem. -/
theorem DiscCover.ae_unique_radial_end_of_hasGreenFunction (p : DiscCover M)
    {q : M} (hG : HasGreenFunction q) :
    ∀ᵐ θ : ℝ, ∃! e : SurfaceEnd M, SurfaceEnd.TendsToEndAlong
      (fun r => p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))
      radialApproach e := by
  have hns : ¬ Subsingleton M := by
    intro h
    let _ : Subsingleton M := h
    exact noncompact_univ M Set.finite_univ.isCompact
  let _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨q', hq'⟩ := exists_ne (p.projection discZero)
  have hG' : HasGreenFunction q' := hasGreenFunction_of_hasGreenFunction hG
  filter_upwards [MCWDClassification.DiscCover.ae_radial_truncatedGreen_zero p hG' hq'.symm]
    with θ hθ
  exact existsUnique_end_of_radial_truncatedGreen_zero hG'
    (coverRadialPath p (circleMap 0 1 θ) (by simp)) hθ

/-- The non-tangential endpoint of Proposition 5.4, with no scalar radial-limit
assumption and no restriction on genus. -/
theorem DiscCover.ae_stolz_end_of_hasGreenFunction (p : DiscCover M)
    {q : M} (hG : HasGreenFunction q) :
    ∀ᵐ θ : ℝ, ∃ e : SurfaceEnd M, ∀ C : ℝ, 0 ≤ C →
      SurfaceEnd.TendsToEndAlong p.projection (stolzApproach (circleMap 0 1 θ) C) e := by
  filter_upwards [MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction p hG]
    with θ hθ
  obtain ⟨e, he, _⟩ := hθ
  exact ⟨e, (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) e).mp he⟩

end MCWDClassification
