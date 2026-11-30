module
public import MCWDClassification.DiscMatrixLiftContinuity

@[expose] public section
open Set Topology
open scoped MatrixGroups
noncomputable section
namespace MCWDClassification

/-- The topology on compatible lifts is determined by the matrix component:
the disc component is already a continuous function of that component. -/
theorem continuous_discMatrixLift_of_matrix {T : Type*} [TopologicalSpace T]
    (p : T → discMatrixLiftGroup)
    (hp : Continuous (fun t => discMatrixLiftRepresentation (p t))) : Continuous p := by
  exact (hp.prodMk (continuous_discMatrixLift_projection_of_matrix p hp)).subtype_mk (fun t => (p t).property)

/-- The faithful matrix representation is a topological embedding, so
subspace discreteness can be transferred to the actual matrix group. -/
theorem discMatrixLiftRepresentation_isEmbedding :
    IsEmbedding discMatrixLiftRepresentation := by
  refine ⟨?_, discMatrixLiftRepresentation_injective⟩
  have hc : Continuous discMatrixLiftRepresentation :=
    continuous_fst.comp continuous_subtype_val
  refine ⟨le_antisymm hc.le_induced ?_⟩
  let t0 : TopologicalSpace discMatrixLiftGroup := inferInstance
  let t : TopologicalSpace discMatrixLiftGroup :=
    TopologicalSpace.induced discMatrixLiftRepresentation inferInstance
  have hid : @Continuous discMatrixLiftGroup discMatrixLiftGroup t t0 id := by
    let : TopologicalSpace discMatrixLiftGroup := t
    apply continuous_discMatrixLift_of_matrix id
    exact continuous_induced_dom
  simpa only [induced_id] using hid.le_induced

/-- The same embedding after restricting to determinant-one lifts. -/
theorem discSpecialMatrixLiftRepresentation_isEmbedding :
    IsEmbedding (fun p : discSpecialMatrixLiftGroup => discMatrixLiftRepresentation p.val) :=
  discMatrixLiftRepresentation_isEmbedding.comp IsEmbedding.subtypeVal

end MCWDClassification

