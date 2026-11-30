module
public import MCWDClassification.ProperSurfaceRegularCoreCovering
public import MCWDClassification.CoveringPathConnectedFamilyCounts
public import MCWDClassification.SurfaceHalfPlaneBoundaryComponents
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Express the existing path-lifting component count using the actual
connected components of a locally path-connected base. A circle
parametrization or disjoint-union replacement is not required. -/
theorem covering_components_bound_of_finite_base_components
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] [Finite (ConnectedComponents Y)]
    (p : E → Y) (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    (d : ℕ) (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d) :
    Finite (ConnectedComponents E) ∧
      Nat.card (ConnectedComponents E) ≤ d * Nat.card (ConnectedComponents Y) := by
  classical
  choose y hy using (fun j : ConnectedComponents Y => ConnectedComponents.surjective_coe j)
  let S := fun j : ConnectedComponents Y => ConnectedComponents.mk ⁻¹' {j}
  have hS (j : ConnectedComponents Y) : IsPathConnected (S j) := by
    change IsPathConnected (ConnectedComponents.mk ⁻¹' {j})
    rw [← hy j, connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent
  have hcover (b : Y) : ∃ j, b ∈ S j := ⟨ConnectedComponents.mk b, rfl⟩
  have hyS (j : ConnectedComponents Y) : y j ∈ S j := hy j
  let : ∀ j, Fintype ↥(p ⁻¹' {y j}) := fun j => (hfin (y j)).fintype
  exact covering_components_bound_of_pathConnected_cover p hp S hS hcover y hyS
    d (fun j => hd (y j))

/-- The map induced on actual geometric frontiers by an open continuous
map. Continuity and openness identify the full preimage of the target
frontier with the source frontier. -/
def frontierMapOfOpenContinuous
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hc : Continuous f) (ho : IsOpenMap f) (Ω : Set Y) :
    frontier (f ⁻¹' Ω) → frontier Ω :=
  fun x => ⟨f x, by
    change x.val ∈ f ⁻¹' frontier Ω
    rw [ho.preimage_frontier_eq_frontier_preimage hc]
    exact x.property⟩

/-- Above the actual regular boundary of a target core, the induced
map on actual frontiers is a finite-fibre covering. This transports the
proved regular-set covering through the actual frontier equality. -/
theorem surface_regular_frontier_isCoveringMap
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    IsCoveringMap (frontierMapOfOpenContinuous f hf.continuous ho Ω) ∧
      ∀ y : frontier Ω,
        ((frontierMapOfOpenContinuous f hf.continuous ho Ω) ⁻¹' {y}).Finite := by
  have hcov := isCoveringMap_restrictPreimage_surface_regular_set f hf ho hp (frontier Ω) hreg
  let e : frontier (f ⁻¹' Ω) ≃ₜ ↥(f ⁻¹' frontier Ω) :=
    Homeomorph.setCongr (ho.preimage_frontier_eq_frontier_preimage hf.continuous Ω).symm
  have hactual : IsCoveringMap (frontierMapOfOpenContinuous f hf.continuous ho Ω) := by
    convert hcov.comp_homeomorph e using 1
    funext x
    apply Subtype.ext
    rfl
  refine ⟨hactual, ?_⟩
  intro y
  have hfinite := finite_fibre_of_proper_open_holomorphic hp ho hf y.val
  apply (hfinite.preimage Subtype.val_injective.injOn).subset
  intro x hx
  exact congrArg Subtype.val hx


/-- The actual geometric boundary-component count satisfies the finite
covering inequality once the common boundary sheet number is known.
The base's finite component family is constructed from its actual
compact real boundary atlas, not from the selected chart circles. -/
theorem surface_regular_boundary_components_bound
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (d : ℕ) (hdegree : ∀ y : frontier Ω,
      Nat.card ↥((frontierMapOfOpenContinuous f hf.continuous ho Ω) ⁻¹' {y}) = d) :
    Finite (ConnectedComponents (frontier (f ⁻¹' Ω))) ∧
      Nat.card (ConnectedComponents (frontier (f ⁻¹' Ω))) ≤
        d * Nat.card (ConnectedComponents (frontier Ω)) := by
  let : ChartedSpace ℝ (frontier Ω) :=
    Classical.choice (exists_chartedSpace_frontier_of_boundary_halfplane_coordinates Ω hboundary)
  let : LocallyPathConnectedSpace (frontier Ω) :=
    ChartedSpace.locallyPathConnectedSpace ℝ (frontier Ω)
  let : Finite (ConnectedComponents (frontier Ω)) :=
    finite_frontier_components_of_compact_closure_halfplane_coordinates Ω hcompact hboundary
  obtain ⟨hcov, hfin⟩ := surface_regular_frontier_isCoveringMap f hf ho hp Ω hreg
  exact covering_components_bound_of_finite_base_components
    (frontierMapOfOpenContinuous f hf.continuous ho Ω) hcov hfin d hdegree

#print axioms covering_components_bound_of_finite_base_components
#print axioms surface_regular_frontier_isCoveringMap
#print axioms surface_regular_boundary_components_bound
end MCWDClassification
