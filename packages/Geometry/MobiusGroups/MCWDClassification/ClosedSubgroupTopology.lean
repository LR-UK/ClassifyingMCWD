module
public import MCWDClassification.ClosedSubgroupCompactModel

@[expose] public section
open Set Function Topology TopologicalSpace Filter
noncomputable section
namespace MCWDClassification

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Topology induced by the compactified closed-set representation.
Its sequence convergence is identified with the paper's clauses below. -/
instance closedSubgroupGeometricTopology : TopologicalSpace (ClosedSubgroup G) :=
  TopologicalSpace.induced compactifyClosedSubgroup inferInstance

theorem closedSubgroupCompactify_isInducing :
    IsInducing (compactifyClosedSubgroup (G := G)) := ⟨rfl⟩

theorem closedSubgroupCompactify_isEmbedding :
    IsEmbedding (compactifyClosedSubgroup (G := G)) :=
  ⟨closedSubgroupCompactify_isInducing, compactifyClosedSubgroup_injective⟩

end MCWDClassification
