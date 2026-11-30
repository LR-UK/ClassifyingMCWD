module
public import MCWDClassification.SingularAnalyticFoliations
public import MCWDClassification.ConnectedLeafPartitions
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Forget the analytic local potentials, retaining the connected leaf partition. -/
def SingularAnalyticFoliation.toConnectedLeafPartition
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (C : SingularAnalyticFoliation M) : ConnectedLeafPartition M where
  leaf := C.leaf
  point_mem := C.point_mem
  connected := C.connected
  leaf_eq := C.leaf_eq

/-- Local plaque equality upgrades refinement to equality of whole leaves
when the target leaves are locally connected. Local connectedness is an
explicit topological obligation, not inferred merely from connectedness. -/
theorem foliation_leaf_eq_of_local_plaques
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (C D : SingularAnalyticFoliation M)
    (hrefine : ∀ x, C.leaf x ⊆ D.leaf x)
    (hlc : ∀ x, LocallyConnectedSpace (D.leaf x))
    (hlocal : ∀ x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      connectedComponentIn (C.leaf x ∩ V) x =
        connectedComponentIn (D.leaf x ∩ V) x) :
    ∀ a, C.leaf a = D.leaf a := by
  exact ConnectedLeafPartition.leaf_eq_of_local_plaques
    C.toConnectedLeafPartition D.toConnectedLeafPartition hrefine hlc hlocal

end MCWDClassification
