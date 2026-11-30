module
public import MCWDClassification.AhlforsUniformPolygonalCaps

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Bornology
open scoped ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- An actual crosscut, including its boundary endpoints, stays in the
closure of its original domain. This supplies the fixed target norm bound. -/
theorem crosscut_range_subset_closure {U : Set ℂ} {p q : ℂ} {γ : Path p q}
    (hp : p ∈ frontier U) (hq : q ∈ frontier U)
    (hγU : ∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U) :
    range γ ⊆ closure U := by
  rintro z ⟨t,rfl⟩
  by_cases h0 : t = 0
  · subst t
    simpa only [γ.source] using frontier_subset_closure hp
  by_cases h1 : t = 1
  · subst t
    simpa only [γ.target] using frontier_subset_closure hq
  exact subset_closure (hγU t h0 h1)

/-- For an ACTUAL fixed bounded polygonal Jordan-bordered target, choose
positive constants before the crosscut. Every sufficiently short crosscut
in actual unit-sphere variation has an actual Jordan cap in U, with spherical
area bounded linearly by that SAME spherical length input. -/
theorem finite_jordan_polygon_uniform_spherical_caps
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hUb : IsBounded U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ A : ℝ,0 < A ∧
      ∀ (p q : ℂ),p ∈ frontier U → q ∈ frontier U →
      ∀ γ : Path p q,Function.Injective γ →
      (∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U) →
      ∀ L : ℝ,0 ≤ L → L < ε →
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal L →
      ∃ e : ℂ ≃ₜ ℂ,TauCeti.IsJordanCurve (chartCrosscutBoundary e γ) ∧
        ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U ∧
        (∫⁻ z in ComplexApproximation.fill (chartCrosscutBoundary e γ),
          ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (A*L) * NNReal.pi) := by
  obtain ⟨ε,hε,A,hA,hcaps⟩ :=
    finite_jordan_polygon_uniform_euclidean_caps hU hUc s hJ hdis hfront hpoly
  obtain ⟨M,hM,hbound⟩ := hUb.closure.exists_pos_norm_le
  let c : ℝ := (1+M^2)/2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨ε/c,div_pos hε hc,A*c,mul_pos hA hc,?_⟩
  intro p q hp hq γ hγ hγU L hL hshort hvar
  have hnorm : ∀ t ∈ (univ : Set unitInterval),‖γ t‖ ≤ M := by
    intro t _
    exact hbound _ (crosscut_range_subset_closure hp hq hγU ⟨t,rfl⟩)
  have hEuclid : eVariationOn γ univ ≤ ENNReal.ofReal (c*L) := by
    have hh := (euclidean_variation_le_spherical_on_bounded_chart hM.le hnorm).trans
      (mul_le_mul' le_rfl hvar)
    simpa only [c,← ENNReal.ofReal_mul hc.le] using hh
  have hsmall : c*L < ε := by
    have := (lt_div_iff₀ hc).mp hshort
    nlinarith
  obtain ⟨e,hJordan,hinside,harea⟩ := hcaps p q hp hq γ hγ hγU (c*L)
    (mul_nonneg hc.le hL) hsmall hEuclid
  refine ⟨e,hJordan,hinside,?_⟩
  simpa only [mul_assoc] using harea

end MCWDClassification
