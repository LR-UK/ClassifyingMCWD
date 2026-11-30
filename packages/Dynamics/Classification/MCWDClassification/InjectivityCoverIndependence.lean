module
public import MCWDClassification.InjectivityRadius
public import MCWDClassification.GeometryCompatibility

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces
variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- The genuine hyperbolic metric is independent of the universal cover. -/
theorem coverMetricSpace_independent (p q : DiscCover M) :
    coverMetricSpace p = coverMetricSpace q := by
  apply MetricSpace.ext
  exact congrArg (fun d : M → M → ℝ => ({ dist := d } : Dist M))
    (funext (fun x => funext (fun y => coverDistance_independent p q x y)))

/-- Consequently the length of each fixed path is cover-independent. -/
theorem hyperbolicPathLength_independent (p q : DiscCover M)
    {x y : M} (γ : Path x y) : hyperbolicPathLength p γ = hyperbolicPathLength q γ := by
  unfold hyperbolicPathLength eVariationOn
  apply iSup_congr
  intro partition
  apply Finset.sum_congr rfl
  intro i hi
  rw [@edist_dist M (coverMetricSpace p).toPseudoMetricSpace,
    @edist_dist M (coverMetricSpace q).toPseudoMetricSpace]
  change ENNReal.ofReal (coverDistance p _ _) = ENNReal.ofReal (coverDistance q _ _)
  rw [coverDistance_independent p q]

/-- The loop definition of injectivity radius does not depend on the
chosen cover; this allows the preferred covers in Proposition 3.4. -/
theorem injectivityRadius_independent (p q : DiscCover M) (x : M) :
    injectivityRadius p x = injectivityRadius q x := by
  unfold injectivityRadius
  apply iInf_congr
  intro γ
  rw [hyperbolicPathLength_independent p q]

end MCWDClassification
