module
public import MCWDClassification.EventualGeometricLimits
public import MCWDClassification.ClosedSubgroupGeometricTopology

@[expose] public section
open Set Filter Topology TopologicalSpace
open scoped Topology
namespace MCWDClassification

/-- The existing compact geometric topology has precisely the author's
revised eventual-selection convergence, since subgroups contain the identity. -/
theorem closedSubgroup_eventual_geometric_tendsto_iff
    {G : Type} [Group G] [TopologicalSpace G] [MetrizableSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {H : ℕ → ClosedSubgroup G} {H₀ : ClosedSubgroup G} :
    Tendsto H atTop (𝓝 H₀) ↔
      EventuallyGeometricallyConverges (fun n => (H n : Set G)) (H₀ : Set G) :=
  closedSubgroup_geometric_tendsto_iff.trans
    (eventuallyGeometricallyConverges_subgroups_iff
      (fun n => (H n).toSubgroup) (H₀ : Set G)).symm

/-- Disc automorphism specialization of the corrected topology comparison. -/
theorem discSubgroup_eventual_geometric_tendsto_iff
    {H : ℕ → ClosedSubgroup DiscAut} {H₀ : ClosedSubgroup DiscAut} :
    Tendsto H atTop (𝓝 H₀) ↔
      EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut))
        (H₀ : Set DiscAut) :=
  closedSubgroup_eventual_geometric_tendsto_iff

end MCWDClassification
