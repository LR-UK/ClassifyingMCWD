module
public import MCWDClassification.Prop52ActualRawCoverGeometry
public import MCWDClassification.Prop52DiscFiniteNonconstantExtraction
public import MCWDClassification.Prop52LocallyUniformSubsequenceCriterion

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- ACTUAL cover convergence, rather than a coordinate-convergence
assumption. Constructed compact univalence and shrinking anchors give finite
holomorphic subsequential limits; primitive periods and source(d) identify
ALL of them with the SAME positive retained coordinate. -/
theorem actual_raw_and_full_cover_tendsto_identity
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    TendstoLocallyUniformlyOn B.raw (retainedPlaneChart A hc) atTop (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun n => (B.cover n : ℂ → ℂ)) id
        atTop (retainedPlaneChart A hc).target := by
  have hzero : ∀ᶠ n in atTop, B.cover n 0 = 0 := by
    filter_upwards [B.data] with n hn
    exact hn.2.2.2.2.2.2.1
  have hj : ∀ᶠ n in atTop, B.multiplier n = 1 ∨ B.multiplier n = -1 := by
    filter_upwards [B.data] with n hn
    obtain ⟨_,_,_,_,_,_,_,_,_,hj,_⟩ := hn
    exact hj
  have hper : ∀ᶠ n in atTop, ∀ r : ℝ,
      B.cover n ((r+C.period n : ℝ) : ℂ) = B.cover n (r : ℂ)+(B.multiplier n : ℂ)*(C.period n : ℂ) := by
    filter_upwards [B.data] with n hn
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hp⟩ := hn
    intro r
    have hh := hp (r : ℂ) (C.real_axis_mem_domain n r)
    simpa only [Complex.ofReal_add,zsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast] using hh
  have hE : ∀ᶠ n in atTop, ∀ ζ ∈ (C.planeChart n).target,
      translationExp (C.period n) (-B.cover n ζ) = C.projectedCoordinate N n ζ := by
    filter_upwards [B.data] with n hn
    obtain ⟨_,_,_,_,_,_,_,he,_⟩ := hn
    exact he
  obtain ⟨a,b,ha,hb,hbound⟩ := C.exists_two_sided_realLift_period_bounds hc
  have hanchor : ∀ᶠ n in atTop, 0 < C.period n ∧
      a*C.period n ≤ ‖(C.realLift n (C.period n) : ℂ)‖ ∧
      ‖(C.realLift n (C.period n) : ℂ)‖ ≤ b*C.period n ∧
      ‖B.raw n (C.realLift n (C.period n))‖ = C.period n := by
    filter_upwards [hbound,B.raw_period_anchor_norm] with n hn hv
    exact ⟨hn.1,hn.2.1,hn.2.2,hv.2⟩
  have hraw : TendstoLocallyUniformlyOn B.raw (retainedPlaneChart A hc) atTop (ball (0 : ℂ) 1) := by
    apply prop52_locallyUniformOn_of_every_cofinal_subsequence _ isOpen_ball
    intro φ hφ
    obtain ⟨ψ,q,hψ,hq,_,_,hqc⟩ := prop52_exists_finite_nonconstant_disc_limit_with_eventual_anchor
      (fun n => B.raw (φ n)) (fun n => (C.realLift (φ n) (C.period (φ n)) : ℂ))
      (fun n => C.period (φ n)) a b ha hb
      (hφ.eventually (B.raw_eventually_holomorphic_and_zero.mono fun _ hn => hn.1))
      (hφ.eventually (B.raw_eventually_holomorphic_and_zero.mono fun _ hn => hn.2))
      (fun r _ hr => hφ.eventually ((B.raw_eventually_injective_on_closed_subdisc hc hu hD r hr).mono
        fun _ hn => hn.mono ball_subset_closedBall))
      ((C.realLift_period_tendsto_zero hc).comp hφ) (hφ.eventually hanchor)
    have hqA : AnalyticOnNhd ℂ q (ball (0 : ℂ) 1) := hq.analyticOnNhd isOpen_ball
    have hpositive := C.actual_disc_subsequence_limit_positive_retained_coordinate
      hc u hu hrec hnon D hD N (fun n => (B.cover n : ℂ → ℂ)) B.multiplier
      hzero hj hper hE (fun n => φ (ψ n)) (hφ.comp hψ.tendsto_atTop) q hqA hqc
    exact ⟨ψ,hqc.congr_right hpositive.1⟩
  refine ⟨hraw,?_⟩
  have hqA : AnalyticOnNhd ℂ (retainedPlaneChart A hc : ℂ → ℂ) (ball (0 : ℂ) 1) := by
    rw [retainedPlaneChart_coe]
    exact (A.prop52_normalized_retained_coordinate_geometry hc).1
  have hfull := C.full_cover_limit_of_disc_pullback_limit hc
    (fun n => (B.cover n : ℂ → ℂ)) (retainedPlaneChart A hc) hqA hraw
  exact hfull.congr_right (fun _ hζ => (retainedPlaneChart A hc).right_inv hζ)
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
