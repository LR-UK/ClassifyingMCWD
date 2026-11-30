module
public import MCWDClassification.MeromorphicWanderingGeometry
public import MCWDClassification.Sections.Section03RadiusPropagation

@[expose] public section
open Set Filter
open scoped Topology
namespace MCWDClassification

/--Source: source/MCWD.pdf.                          
                                                                               -/
theorem proposition_1_4 (f : WanderingDynamics.PlaneMeromorphicMap)
    (U : Set ℂ) (hU : f.IsWanderingDomain U) (z₀ : U) (nk : ℕ → ℕ)
    (hz : Tendsto (fun k => f.wanderingOrbitInjectivityRadius hU z₀ (nk k) z₀)
      atTop (𝓝 0)) :
    ∀ w : U, Tendsto (fun k => f.wanderingOrbitInjectivityRadius hU z₀ (nk k) w)
      atTop (𝓝 0) := by
  intro w
  exact proposition_3_4 (f.wanderingSystem hU hU.nonconstant z₀.property)
    (f.wanderingInitialPoint hU z₀ z₀) nk hz (f.wanderingInitialPoint hU z₀ w)

end MCWDClassification
