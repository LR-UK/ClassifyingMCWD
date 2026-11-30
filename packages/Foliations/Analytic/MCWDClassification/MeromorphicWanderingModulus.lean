module
public import MCWDClassification.ThinIntrinsicModulus
public import MCWDClassification.MeromorphicWanderingBehaviour

@[expose] public section
open Set Filter Topology
open scoped ENNReal
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Intrinsic conformal annulus modulus of the actual nth forward Fatou
component; the total definition is used only with eventual annulus models. -/
def wanderingModulus (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (n : ℕ) : ℝ≥0∞ :=
  conformalAnnulusModulus ((f.wanderingModel hU).U n)

/-- The modulus-divergence clause of Theorem 1.8, stated using the
original wandering-domain hypotheses. -/
theorem wanderingModulus_tendsto_top
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hF : f.WanderingInfinitesimallyEventuallyIsometric hU)
    (hthin : f.WanderingEssentiallyThin hU) :
    Tendsto (f.wanderingModulus hU) atTop (𝓝 ⊤) := by
  exact thin_eventually_isometric_intrinsic_modulus_tendsto_top (f.wanderingModel hU)
    ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hF)
    ((f.wanderingEssentiallyThin_iff hU).mp hthin)

end WanderingDynamics.PlaneMeromorphicMap
