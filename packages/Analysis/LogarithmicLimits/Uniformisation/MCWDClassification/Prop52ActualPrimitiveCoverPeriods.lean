module
public import MCWDClassification.Prop52ActualCoverDeckRoot
public import MCWDClassification.Prop52MinimizingPrimitiveGenerator
public import MCWDClassification.Prop52ActualMaximalRoundKernel

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The integer multiplier of EVERY constructed actual normalized inverse
cover is ±1. The same minimizing period/generator and same ambient map are
retained. Its sign remains a separate orientation argument. -/
theorem eventually_actual_cover_equivalence_primitive_period
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, 0 < C.period n ∧ ∀ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = C.maximalRoundPreimage N n →
      e.target = (fun ζ : ℂ => translationExp (C.period n) (-ζ)) ⁻¹'
        prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) →
      ContinuousOn e (C.planeChart n).target → e 0 = 0 →
      (∀ ζ ∈ (C.planeChart n).target,
        translationExp (C.period n) (-e ζ) = C.projectedCoordinate N n ζ) →
      (∀ ζ ∈ e.target, C.projectedCoordinate N n (e.symm ζ) =
        translationExp (C.period n) (-ζ)) →
      ∃ j : ℤ, (j = 1 ∨ j = -1) ∧
        (∀ ζ ∈ (C.planeChart n).target,
          e (ζ+(C.period n : ℂ)) = e ζ+((j • C.period n : ℝ) : ℂ)) ∧
        ∃ δ : discDeckGroup (P.cover (n+A.cutoff)),
          (∀ a : unitDisc, e (C.coordinate n (δ.val.val a)) =
            e (C.coordinate n a)+(C.period n : ℂ)) ∧ δ^j = C.generator n := by
  obtain ⟨ρ,hρ,hstrip⟩ := C.exists_actual_maximal_round_preimage_strip_and_periods hc u hu D hD N
  have hlate := (tendsto_add_atTop_nat A.cutoff).eventually
    (C.eventually_actual_maximal_round_inner_boundary hc u hu D hD N)
  filter_upwards [hstrip,hlate,C.translation,C.eventually_actual_negative_lift_integer_period N]
    with n hn hbase htrans hint
  refine ⟨htrans.1,?_⟩
  intro e hs hb he he0 hfac hback
  obtain ⟨j,hj⟩ := hint.2 e he hfac
  have hreturn : ((C.period n : ℝ) : ℂ) ∈ C.maximalRoundPreimage N n :=
    hn.2.2.2.2 (by
      change |((C.period n : ℂ).im)| < ρ
      simpa only [Complex.ofReal_im,abs_zero] using hρ)
  obtain ⟨δ,hδ,hroot⟩ := C.actual_cover_equivalence_deck_root N n htrans.1 htrans.2
    hbase.1 hreturn e hs hb he he0 hfac hback j hj
  exact ⟨j,C.generator_zpow_root_exponent n δ j hroot,hj,δ,hδ,hroot⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

