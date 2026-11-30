module
public import MCWDClassification.CompactifiedSequenceSelection
public import MCWDClassification.GeometricLimits
public import Mathlib.Topology.Sequences

@[expose] public section
open Set Function Topology TopologicalSpace Filter
noncomputable section
namespace MCWDClassification

section Topological
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The underlying closed set of a closed subgroup. -/
def closedSubgroupClosedSet (H : ClosedSubgroup G) : Closeds G := ⟨H, H.isClosed'⟩

/-- Closed subgroups represented in the compact ambient closed-set model. -/
def compactifyClosedSubgroup (H : ClosedSubgroup G) : ClosedSetCompactification G :=
  compactifyClosedSet (closedSubgroupClosedSet H)

@[simp] theorem coe_mem_compactifyClosedSubgroup (H : ClosedSubgroup G) (x : G) :
    (x : OnePoint G) ∈ (compactifyClosedSubgroup H).val ↔ x ∈ H :=
  coe_mem_compactifyClosedSet (closedSubgroupClosedSet H) x

theorem compactifyClosedSubgroup_injective : Injective (compactifyClosedSubgroup (G := G)) := by
  intro H K h
  apply SetLike.ext
  intro x
  rw [← coe_mem_compactifyClosedSubgroup, ← coe_mem_compactifyClosedSubgroup, h]

end Topological

section Metric
variable {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- A sequential limit of compactified closed subgroups is represented by a
closed subgroup. Identity supplies the nonempty terms required for selection. -/
theorem isSeqClosed_compactified_subgroups :
    IsSeqClosed (Set.range (compactifyClosedSubgroup (G := G))) := by
  intro K L hK ht
  choose H hH using hK
  let F : ℕ → Closeds G := fun n => closedSubgroupClosedSet (H n)
  let D : Closeds G := decompactifyClosedSet L
  have hlim : Tendsto (fun n => compactifyClosedSet (F n)) atTop
      (𝓝 (compactifyClosedSet D)) := by
    rw [show compactifyClosedSet D = L from compactify_decompactify L]
    exact ht.congr' (Eventually.of_forall (fun n => (hH n).symm))
  have hg : GeometricallyConverges (fun n => (H n : Set G)) (D : Set G) :=
    compactified_implies_geometric hlim (fun n => ⟨1, (H n).one_mem⟩)
  let HL : ClosedSubgroup G := geometricLimitClosedSubgroup
    (fun n => (H n).toSubgroup) (D : Set G) D.isClosed hg
  refine ⟨HL, ?_⟩
  have he : closedSubgroupClosedSet HL = D := by
    ext x
    rfl
  change compactifyClosedSet (closedSubgroupClosedSet HL) = L
  rw [he]
  exact compactify_decompactify L

/-- Once the ambient model is sequential, its subgroup locus is closed. -/
theorem isClosed_compactified_subgroups
    [SequentialSpace (ClosedSetCompactification G)] :
    IsClosed (Set.range (compactifyClosedSubgroup (G := G))) :=
  isSeqClosed_compactified_subgroups.isClosed

/-- Compactness of the subgroup locus under the explicit sequentiality input.
The input must be established for the automorphism model before specialization. -/
theorem isCompact_compactified_subgroups
    [SequentialSpace (ClosedSetCompactification G)] :
    IsCompact (Set.range (compactifyClosedSubgroup (G := G))) :=
  isClosed_compactified_subgroups.isCompact

end Metric
end MCWDClassification

