module
public import MCWDClassification.MeromorphicProperConnectivity
public import FunctionTheory.Meromorphic.RationalInfinity

@[expose] public section
noncomputable section
open Set

namespace MCWDClassification

/-- The remaining nonproper branch of Bolsch's mapping theorem, stated for
actual forward Fatou restrictions of a transcendental meromorphic map.
This is an explicit external proposition, not an axiom or a proved theorem.
The proper branch is already proved in `MeromorphicProperConnectivity`. -/
def NonproperBolschConnectivity : Prop :=
  ∀ (f : WanderingDynamics.PlaneMeromorphicMap),
    ¬ FunctionTheory.IsRationalMeromorphic f.representative →
    ∀ (hn : ¬ ∃ c, ∀ w, f.representative w = c)
      {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ),
      ¬ IsProperMap (f.forwardComponentMap hn hz n) →
      3 ≤ sphereConnectivity (f.forwardComponent z (n + 1) : Set ℂ) →
      sphereConnectivity (f.forwardComponent z n : Set ℂ) = ⊤

end MCWDClassification

namespace WanderingDynamics.PlaneMeromorphicMap

/-- Conditional Bolsch connectivity monotonicity. The proper case uses
proved planar Riemann--Hurwitz; only the nonproper case uses `hBolsch`. -/
theorem forwardComponent_target_connectivity_le_source_of_nonproperBolsch
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hthree : 3 ≤ MCWDClassification.sphereConnectivity
      (f.forwardComponent z (n + 1) : Set ℂ)) :
    MCWDClassification.sphereConnectivity (f.forwardComponent z (n + 1) : Set ℂ) ≤
      MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) := by
  by_cases hp : IsProperMap (f.forwardComponentMap hn hz n)
  · exact f.proper_forwardComponent_target_connectivity_le_source hn hz n hp hthree
  · rw [hBolsch f htrans hn hz n hp hthree]
    exact le_top

/-- With finite source connectivity and target connectivity at least three,
the conditional nonproper branch forces the actual Fatou restriction to be proper. -/
theorem forwardComponentMap_isProperMap_of_finite_connectivity_of_nonproperBolsch
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hfinite : MCWDClassification.sphereConnectivity
      (f.forwardComponent z n : Set ℂ) ≠ ⊤)
    (hthree : 3 ≤ MCWDClassification.sphereConnectivity
      (f.forwardComponent z (n + 1) : Set ℂ)) :
    IsProperMap (f.forwardComponentMap hn hz n) := by
  by_contra hp
  exact hfinite (hBolsch f htrans hn hz n hp hthree)

end WanderingDynamics.PlaneMeromorphicMap
