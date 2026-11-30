module
public import MCWDClassification.Prop52NegativeLiftIntegerPeriod

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The SAME globally normalized negative-exponential lift of the actual
full projection has a single integral period multiplier. This holds for any
chosen lift, so the inverse-cover construction may retain its own witness. -/
theorem eventually_actual_negative_lift_integer_period
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A)
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, 0 < C.period n ∧ ∀ Φ : ℂ → ℂ,
      ContinuousOn Φ (C.planeChart n).target →
      (∀ ζ ∈ (C.planeChart n).target,
        translationExp (C.period n) (-Φ ζ) = C.projectedCoordinate N n ζ) →
      ∃ j : ℤ, ∀ ζ ∈ (C.planeChart n).target,
        Φ (ζ+(C.period n : ℂ)) = Φ ζ + ((j • C.period n : ℝ) : ℂ) := by
  filter_upwards [C.projectedCoordinate_periods N] with n hn
  refine ⟨hn.1, ?_⟩
  intro Φ hΦ hE
  have hpre : IsPreconnected (C.planeChart n).target := by
    rw [C.planeChart_target]
    rcases C.image n with heq | ⟨b, _, heq⟩
    · rw [heq]; exact (convex_halfSpace_im_gt (-1)).isPreconnected
    · rw [heq]; exact ((convex_halfSpace_im_gt (-1)).inter (convex_halfSpace_im_lt b)).isPreconnected
  have h0 : (0 : ℂ) ∈ C.fullCoordinateDomain n := by
    change (0 : ℂ) ∈ (C.planeChart n).target
    simpa only [Complex.ofReal_zero] using C.real_axis_mem_domain n 0
  exact prop52_negative_exponential_lift_integer_period (C.fullCoordinateDomain n) hpre h0
    (C.period n) (C.period n) hn.1 (C.domain_add_real n (C.period n))
    (C.projectedCoordinate N n) Φ hΦ hE (fun ζ hζ => (hn.2 ζ hζ).2)
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

