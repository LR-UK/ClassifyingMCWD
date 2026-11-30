module
public import TauCeti.Topology.ClusterSet
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section
open Set Filter
open scoped Topology
namespace MCWDClassification

/-- Cluster sets at finite source points are unchanged by expressing the
approach set in the one-point compactification. The value chosen at
infinity is irrelevant because infinity is outside the approach set. -/
theorem clusterSetOn_onePoint_elim_at_coe
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (atInfinity : Y) (A : Set X) (a : X) :
    TauCeti.clusterSetOn (fun q : OnePoint X => q.elim atInfinity f)
      (((↑) : X → OnePoint X) '' A) (a : OnePoint X) = TauCeti.clusterSetOn f A a := by
  ext y
  simp only [TauCeti.mem_clusterSetOn_iff, mapClusterPt_def,
    OnePoint.nhdsWithin_coe_image, map_map, Function.comp_def, OnePoint.elim_some]

/-- The actual spherical frontier agrees with the plane frontier at
finite points; this uses Mathlib's open embedding of the plane. -/
theorem coe_mem_frontier_onePoint_image_iff
    {X : Type*} [TopologicalSpace X] (A : Set X) (a : X) :
    (a : OnePoint X) ∈ frontier (((↑) : X → OnePoint X) '' A) ↔ a ∈ frontier A := by
  change a ∈ ((↑) : X → OnePoint X) ⁻¹' frontier (((↑) : X → OnePoint X) '' A) ↔ _
  rw [OnePoint.isOpenMap_coe.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe,
    preimage_image_eq _ OnePoint.coe_injective]

end MCWDClassification
