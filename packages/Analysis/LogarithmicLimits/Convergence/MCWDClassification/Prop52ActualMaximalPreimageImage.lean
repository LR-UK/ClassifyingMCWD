module
public import MCWDClassification.Prop52ActualMaximalPreimagePeriods
public import MCWDClassification.Prop52ActualMaximalRoundKernel

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The actual based maximal-round preimage projects onto its WHOLE
physical maximal centred round annulus. Path lifting discharges onto-ness;
no model-image assumption is inserted. -/
theorem eventually_maximalRoundPreimage_image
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
    ∀ᶠ n in atTop, (C.projectedCoordinate N n) '' C.maximalRoundPreimage N n =
      prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) := by
  have hlate := (tendsto_add_atTop_nat A.cutoff).eventually
    (C.eventually_actual_maximal_round_inner_boundary hc u hu D hD N)
  filter_upwards [hlate] with n hn
  exact C.preimage_component_image N n _
    (prop52_maximalRoundRegion_open _ (N.planeDomain (n+A.cutoff)).isOpen)
    ⟨⟨1, hn.1⟩, isPreconnected_connectedComponentIn⟩
    (prop52_maximalRoundRegion_subset _) hn.1
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
