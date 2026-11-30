module
public import MCWDClassification.ClosedSubgroupTopology
public import MCWDClassification.GeometricTopologyComparison
public import MCWDClassification.DiscSubgroupCompactness

@[expose] public section
open Set Function Topology TopologicalSpace Filter
noncomputable section
namespace MCWDClassification

variable {G : Type} [Group G] [TopologicalSpace G]

variable [MetrizableSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

theorem closedSubgroupCompactify_isClosedEmbedding :
    IsClosedEmbedding (compactifyClosedSubgroup (G := G)) where
  toIsEmbedding := closedSubgroupCompactify_isEmbedding
  isClosed_range := isClosed_compactified_subgroups_of_secondCountable

instance closedSubgroupGeometricCompactSpace : CompactSpace (ClosedSubgroup G) :=
  closedSubgroupCompactify_isClosedEmbedding.compactSpace

omit [IsTopologicalGroup G] in
/-- Subgroups contain the identity, so no extra nonemptiness hypothesis is
needed to match the original two clauses of Definition 2.7. -/
theorem closedSubgroup_geometric_tendsto_iff {H : ℕ → ClosedSubgroup G}
    {H₀ : ClosedSubgroup G} :
    Tendsto H atTop (𝓝 H₀) ↔
      GeometricallyConverges (fun n => (H n : Set G)) (H₀ : Set G) :=
  closedSubgroupCompactify_isInducing.tendsto_nhds_iff.trans
    (compactified_iff_geometric
      (F := fun n => closedSubgroupClosedSet (H n))
      (F₀ := closedSubgroupClosedSet H₀) (fun n => ⟨1, (H n).one_mem⟩))

/-- Compactness for the disc automorphism group in the topology whose sequence
convergence is exactly the manuscript's geometric convergence. -/
theorem discSubgroup_geometric_compact : CompactSpace (ClosedSubgroup DiscAut) :=
  inferInstance

theorem discSubgroup_geometric_tendsto_iff {H : ℕ → ClosedSubgroup DiscAut}
    {H₀ : ClosedSubgroup DiscAut} :
    Tendsto H atTop (𝓝 H₀) ↔
      GeometricallyConverges (fun n => (H n : Set DiscAut)) (H₀ : Set DiscAut) :=
  closedSubgroup_geometric_tendsto_iff

end MCWDClassification
