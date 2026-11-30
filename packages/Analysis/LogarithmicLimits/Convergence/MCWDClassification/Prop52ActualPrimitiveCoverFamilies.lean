module
public import MCWDClassification.Prop52ActualPrimitiveCoverPeriods
public import MCWDClassification.Prop52EventualActualCoverEquivalence
public import MCWDClassification.Prop52ActualCompactDiscCoverDomain
public import MCWDClassification.Prop52ActualRealLiftAnchorBounds

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- A constructed family of the actual based round-cover equivalences.
Its fields retain the same full-coordinate map, normalized period and
physical maximal round region. Existence below proves all geometric data. -/
structure ActualPrimitiveCoverFamily (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) where
  cover : ℕ → OpenPartialHomeomorph ℂ ℂ
  multiplier : ℕ → ℤ
  data : ∀ᶠ n in atTop, 0 < C.period n ∧
    (cover n).source = C.maximalRoundPreimage N n ∧
    (cover n).target = (fun ζ : ℂ => translationExp (C.period n) (-ζ)) ⁻¹'
      prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) ∧
    DifferentiableOn ℂ (cover n) (C.planeChart n).target ∧
    DifferentiableOn ℂ (cover n) (cover n).source ∧
    DifferentiableOn ℂ (cover n).symm (cover n).target ∧
    cover n 0 = 0 ∧
    (∀ ζ ∈ (C.planeChart n).target,
      translationExp (C.period n) (-cover n ζ) = C.projectedCoordinate N n ζ) ∧
    (∀ ζ ∈ (cover n).target, C.projectedCoordinate N n ((cover n).symm ζ) =
      translationExp (C.period n) (-ζ)) ∧
    (multiplier n = 1 ∨ multiplier n = -1) ∧
    (∀ ζ ∈ (C.planeChart n).target,
      cover n (ζ+(C.period n : ℂ)) = cover n ζ+((multiplier n • C.period n : ℝ) : ℂ))

/-- Construct ONE witness family, retaining all previous covering, primitive
period and harmonic normalizations. Only its irrelevant finite head is chosen
arbitrarily; the proof uses the established actual equivalence/root results. -/
theorem exists_actual_primitive_cover_family
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) : Nonempty (ActualPrimitiveCoverFamily C N) := by
  classical
  let Q (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ) (j : ℤ) : Prop :=
    0 < C.period n ∧ e.source = C.maximalRoundPreimage N n ∧
    e.target = (fun ζ : ℂ => translationExp (C.period n) (-ζ)) ⁻¹'
      prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) ∧
    DifferentiableOn ℂ e (C.planeChart n).target ∧
    DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target ∧ e 0 = 0 ∧
    (∀ ζ ∈ (C.planeChart n).target,
      translationExp (C.period n) (-e ζ) = C.projectedCoordinate N n ζ) ∧
    (∀ ζ ∈ e.target, C.projectedCoordinate N n (e.symm ζ) = translationExp (C.period n) (-ζ)) ∧
    (j = 1 ∨ j = -1) ∧
    (∀ ζ ∈ (C.planeChart n).target, e (ζ+(C.period n : ℂ)) = e ζ+((j • C.period n : ℝ) : ℂ))
  have hlate : ∀ᶠ n in atTop, ∃ e j, Q n e j := by
    filter_upwards [C.eventually_actual_maximal_round_cover_equivalence hc u hu D hD N,
      C.eventually_actual_cover_equivalence_primitive_period hc u hu D hD N] with n hn hp
    obtain ⟨e,hs,hb,hd,hds,hdi,he0,hfac,hback,_⟩ := hn.2
    obtain ⟨j,hj,hper,_⟩ := hp.2 e hs hb hd.continuousOn he0 hfac hback
    exact ⟨e,j,hn.1,hs,hb,hd,hds,hdi,he0,hfac,hback,hj,hper⟩
  obtain ⟨m,e0,j0,_⟩ := hlate.exists
  have hall (n : ℕ) : ∃ e j, (∃ e' j', Q n e' j') → Q n e j := by
    by_cases h : ∃ e j, Q n e j
    · obtain ⟨e,j,h⟩ := h
      exact ⟨e,j,fun _ => h⟩
    · exact ⟨e0,j0,fun hh => False.elim (h hh)⟩
  choose e j he using hall
  exact ⟨e,j,hlate.mono fun n hn => he n hn⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
