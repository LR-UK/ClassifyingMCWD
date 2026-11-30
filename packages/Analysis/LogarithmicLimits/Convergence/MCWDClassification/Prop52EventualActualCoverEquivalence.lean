module
public import MCWDClassification.Prop52ActualMaximalRoundCoverEquivalence
public import MCWDClassification.Prop52ActualMaximalRoundKernel

/-! The cover equivalences are constructed for the actual eventual
maximal round annuli, using the same retained positive minimizing period. -/
@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Actual inverse cover equivalences for the author's one maximal centred
round-annulus sequence. Both the full normalized lift and inverse relation
are retained; simple connectedness of its based preimage is a conclusion. -/
theorem eventually_actual_maximal_round_cover_equivalence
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
    ∀ᶠ n in atTop, 0 < C.period n ∧ ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = C.maximalRoundPreimage N n ∧
      e.target = (fun ζ : ℂ => translationExp (C.period n) (-ζ)) ⁻¹'
        prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) ∧
      DifferentiableOn ℂ e (C.planeChart n).target ∧
      DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target ∧ e 0 = 0 ∧
      (∀ ζ ∈ (C.planeChart n).target,
        translationExp (C.period n) (-e ζ) = C.projectedCoordinate N n ζ) ∧
      (∀ ζ ∈ e.target, C.projectedCoordinate N n (e.symm ζ) =
        translationExp (C.period n) (-ζ)) ∧
      SimplyConnectedSpace (C.maximalRoundPreimage N n) := by
  have hlate := (tendsto_add_atTop_nat A.cutoff).eventually
    (C.eventually_actual_maximal_round_inner_boundary hc u hu D hD N)
  filter_upwards [hlate, C.projectedCoordinate_periods N] with n hn hp
  exact ⟨hp.1, C.exists_actual_maximal_round_cover_equivalence N n (C.period n) hp.1 hn.1⟩

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
