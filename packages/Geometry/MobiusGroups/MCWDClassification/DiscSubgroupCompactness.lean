module
public import MCWDClassification.OnePointCountability
public import MCWDClassification.ClosedSubgroupCompactModel
public import MCWDClassification.DiscAutomorphismValueDirection
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section
open Set Function Topology TopologicalSpace
noncomputable section
namespace MCWDClassification

/-- Closedness of the subgroup locus with the ambient sequentiality discharged. -/
theorem isClosed_compactified_subgroups_of_secondCountable {G : Type}
    [Group G] [TopologicalSpace G] [MetrizableSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] :
    IsClosed (Set.range (compactifyClosedSubgroup (G := G))) := by
  let : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let : SequentialSpace (ClosedSetCompactification G) :=
    closedSetCompactification_sequential
  exact isClosed_compactified_subgroups

/-- Compactness of the closed subgroup locus for the compactified topology. -/
theorem isCompact_compactified_subgroups_of_secondCountable {G : Type}
    [Group G] [TopologicalSpace G] [MetrizableSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] :
    IsCompact (Set.range (compactifyClosedSubgroup (G := G))) :=
  isClosed_compactified_subgroups_of_secondCountable.isCompact

instance discAutMetrizableSpace : MetrizableSpace DiscAut :=
  discAutParameterHomeomorph.isEmbedding.metrizableSpace

/-- Compactness for the actual disc automorphism group in its verified uniform
 topology. Identification of the induced subgroup topology with both sequential
 clauses of the manuscript still requires the converse comparison. -/
theorem discAut_compactified_subgroups_compact :
    IsCompact (Set.range (compactifyClosedSubgroup (G := DiscAut))) :=
  isCompact_compactified_subgroups_of_secondCountable

end MCWDClassification
