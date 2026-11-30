module
public import MCWDClassification.DiscAutomorphismTopologyEquivalence

@[expose] public section
open Set Function Topology Filter
open scoped UniformConvergence
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The underlying complex-valued map, in Mathlib's uniform-convergence space. -/
def discAutUniformFunction (e : DiscAut) : unitDisc →ᵤ ℂ :=
  UniformFun.ofFun (fun z => (e.val z : ℂ))

/-- The uniform-convergence space induces exactly the constructed topology. -/
theorem discAutUniformFunction_isInducing : IsInducing discAutUniformFunction := by
  apply isInducing_iff_nhds.mpr
  intro e₀
  apply le_antisymm
  · apply map_le_iff_le_comap.mp
    change Tendsto discAutUniformFunction (𝓝 e₀) (𝓝 (discAutUniformFunction e₀))
    exact UniformFun.tendsto_iff_tendstoUniformly.mpr
      (discAut_tendstoUniformly (e := id) tendsto_id)
  · have ht : Tendsto discAutUniformFunction
        (comap discAutUniformFunction (𝓝 (discAutUniformFunction e₀)))
        (𝓝 (discAutUniformFunction e₀)) := tendsto_comap
    have hu := UniformFun.tendsto_iff_tendstoUniformly.mp ht
    have h := discAut_tendsto_of_tendstoUniformly (e := id) (e₀ := e₀) hu
    simpa only [tendsto_id'] using h

/-- A faithful topological representation by Euclidean uniform-convergence maps. -/
theorem discAutUniformFunction_isEmbedding : IsEmbedding discAutUniformFunction := by
  refine ⟨discAutUniformFunction_isInducing, ?_⟩
  intro e f h
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  exact congrArg (fun g : unitDisc →ᵤ ℂ => UniformFun.toFun g z) h

/-- Exact topology equality, not merely equivalence of sequential convergence. -/
theorem discAutTopology_eq_uniform :
    discAutTopology = TopologicalSpace.induced discAutUniformFunction inferInstance :=
  discAutUniformFunction_isInducing.eq_induced

end MCWDClassification
