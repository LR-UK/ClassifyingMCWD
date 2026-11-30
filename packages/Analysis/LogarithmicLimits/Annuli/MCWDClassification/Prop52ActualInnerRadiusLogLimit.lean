module
public import MCWDClassification.Prop52ActualExactRadiusPeriodComparison
public import MCWDClassification.Prop52ActualScaledOrbitLogLimit
public import MCWDClassification.Prop52FinitePrefixConvergence
public import MCWDClassification.Prop52LogarithmicNormalization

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

/-- The full Proposition5.2 limit for the SAME retained family and actual
normalized embeddings, with the EXACT manuscript minimal inner radius.
Actual positivity and period/log-radius comparison are proved dependencies;
no annulus, kernel, modulus or convergence conclusion is a hypothesis. -/
theorem actual_exact_radius_orbit_log_limit
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    (∀ᶠ n in atTop, 0 < prop52InnerRadius (N.planeDomain n) ∧
      prop52InnerRadius (N.planeDomain n) < 1) ∧
    Tendsto (fun n => prop52InnerRadius (N.planeDomain n)) atTop (𝓝 0) ∧
    TendstoLocallyUniformly
      (fun n (x : F.U 0) => Real.log ‖N.embedding n (F.orbit x n)‖ /
        |Real.log (prop52InnerRadius (N.planeDomain n))|)
      (fun x => u 0 x/u 0 z-1) atTop := by
  obtain ⟨M,_,hm⟩ := B.actual_exact_inner_radius_period_bounded_difference hc hu hrec hnon hD
  have hpos : ∀ᶠ n in atTop, 0 < prop52InnerRadius (N.planeDomain n) ∧
      prop52InnerRadius (N.planeDomain n) < 1 := by
    rw [←map_add_atTop_eq_nat A.cutoff,eventually_map]
    exact hm.mono fun _ hn => ⟨hn.1,hn.2.1⟩
  have hscaled := B.actual_scaled_orbit_log_tendsto_harmonic_ratio hc hu hrec hnon hD
  have hratio := B.actual_exact_inner_radius_period_ratio_tendsto_one hc hu hrec hnon hD
  have hcont : Continuous (fun x : F.U 0 => u 0 x/u 0 z-1) :=
    ((u 0).continuous.div_const _).sub continuous_const
  have hnormalized := prop52_logarithmic_denominator_change C.period
    (fun n => |Real.log (prop52InnerRadius (N.planeDomain (n+A.cutoff)))|)
    (fun n (x : F.U 0) => Real.log ‖N.embedding (n+A.cutoff) (F.orbit x (n+A.cutoff))‖)
    (fun x => u 0 x/u 0 z-1) hcont hscaled hratio
  exact ⟨hpos,C.actual_exact_inner_radius_tendsto_zero hc u hu D hD N,
    (prop52_locallyUniform_nat_add_iff _ _ A.cutoff).mp hnormalized⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
