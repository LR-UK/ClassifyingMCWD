module
public import MCWDClassification.Prop52ActualExactRadiusInverseBound
public import MCWDClassification.Prop52ActualLowerCollarRoundExtraction
public import MCWDClassification.Prop52ActualCollarRoundRadiusConnection
public import MCWDClassification.Prop52ExactRadiusModulusComparison

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- The author's FULL exact inner-radius/period comparison. It combines
constructed embedded collars, proved uniform fixed-centre round extraction,
actual Jordan-side placement and actual inverse-strip comparison. The
radius is the SAME manuscript minimum with outer radius exactly1. -/
theorem actual_exact_inner_radius_period_bounded_difference
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      0 < prop52InnerRadius (N.planeDomain (n+A.cutoff)) ∧
      prop52InnerRadius (N.planeDomain (n+A.cutoff)) < 1 ∧
      abs (2*Real.pi/C.period n -
        abs (Real.log (prop52InnerRadius (N.planeDomain (n+A.cutoff))))) ≤ M := by
  obtain ⟨K,L,hK,hL,hround⟩ := B.exists_actual_lower_collar_round_subannuli hc hu hrec hnon hD
  refine ⟨2*Real.pi*L+Real.log 2,by positivity,?_⟩
  filter_upwards [hround,
    B.eventually_lower_collar_round_image_bounds_exact_radius hc hu hrec hnon hD K hK,
    B.actual_exact_inner_radius_positive_and_log_upper hc hu hrec hnon hD]
      with n hn hcirc hupp
  obtain ⟨ht,_,hfib,r,s,hr,hrs,hsub,hmod⟩ := hn
  obtain ⟨hrnr,hs⟩ := hcirc hfib r s hr hrs hsub
  exact ⟨hupp.1,hupp.2.1,prop52_exact_log_radius_comparison _ r s (C.period n) L
    hupp.1 hupp.2.1 hr hrs hs hrnr ht hL hmod hupp.2.2⟩

/-- The normalization multiplier of the author's sketch tends1 for the
EXACT manuscript inner radius and SAME actual minimizing period. -/
theorem actual_exact_inner_radius_period_ratio_tendsto_one
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    Tendsto (fun n => C.period n *
      abs (Real.log (prop52InnerRadius (N.planeDomain (n+A.cutoff))))/(2*Real.pi))
      atTop (𝓝 1) := by
  obtain ⟨M,hM,hm⟩ := B.actual_exact_inner_radius_period_bounded_difference hc hu hrec hnon hD
  exact prop52_period_log_ratio_tendsto_one _ _ C.period_limit
    (C.translation.mono fun _ h => h.1) M hM (hm.mono fun _ h => h.2.2)

/-- Reciprocal normalization, ready to multiply the already checked
locally uniform scaled orbit-log limit in the final Proposition5.2. -/
theorem actual_exact_inner_radius_reciprocal_ratio_tendsto_one
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    Tendsto (fun n => (2*Real.pi/C.period n) /
      abs (Real.log (prop52InnerRadius (N.planeDomain (n+A.cutoff))))) atTop (𝓝 1) := by
  have hh := (B.actual_exact_inner_radius_period_ratio_tendsto_one hc hu hrec hnon hD).inv₀
    (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun n => (2*Real.pi/C.period n) /
      abs (Real.log (prop52InnerRadius (N.planeDomain (n+A.cutoff))))) =
      (fun n => (C.period n*abs (Real.log (prop52InnerRadius (N.planeDomain (n+A.cutoff))))/
        (2*Real.pi))⁻¹) := by
    funext n
    simp only [mul_inv_rev,div_eq_mul_inv,inv_inv]
    ring
  rw [heq]
  simpa only [inv_one] using hh
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
