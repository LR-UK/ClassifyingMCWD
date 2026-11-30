module
public import MCWDClassification.MeromorphicWanderingDistortion
public import MCWDClassification.Sections.Section03Distortion

@[expose] public section
open Set Filter
open scoped Topology BigOperators
namespace MCWDClassification

/--Source: source/MCWD.pdf.                      
                                                                        
                                                                   -/
theorem proposition_1_1 (f : WanderingDynamics.PlaneMeromorphicMap)
    (U : Set ℂ) (hU : f.IsWanderingDomain U) (z w : U) :
    (∀ n : ℕ,
      Real.exp (-2 * f.wanderingOrbitDistance hU z 0 z w) * (1 - f.wanderingDistortion hU z n w) ≤
        1 - f.wanderingDistortion hU z n z ∧
      1 - f.wanderingDistortion hU z n z ≤
        Real.exp (2 * f.wanderingOrbitDistance hU z 0 z w) * (1 - f.wanderingDistortion hU z n w)) ∧
    (Summable (fun n => 1 - f.wanderingDistortion hU z n z) ↔
      Summable (fun n => 1 - f.wanderingDistortion hU z n w)) ∧
    (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - f.wanderingDistortion hU z n z)) atTop atTop ↔
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - f.wanderingDistortion hU z n w)) atTop atTop) ∧
    (Set.Finite {n | 1 - f.wanderingDistortion hU z n z ≠ 0} ↔
      Set.Finite {n | 1 - f.wanderingDistortion hU z n w ≠ 0}) := by
  exact proposition_3_3 (f.wanderingSystem hU hU.nonconstant z.property)
    (f.wanderingInitialPoint hU z z) (f.wanderingInitialPoint hU z w)

end MCWDClassification
