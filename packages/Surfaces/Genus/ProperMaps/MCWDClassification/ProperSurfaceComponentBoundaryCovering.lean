module
public import MCWDClassification.ProperSurfaceComponentRegularCore
public import MCWDClassification.SurfaceRegularBoundaryCovering

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The actual frontier of one chosen source component covers the actual
target frontier. Its fibres are exactly the fibres in that component
closure, with no contribution from other preimage components. -/
theorem exists_surface_component_boundary_covering
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : M) (ha : a ∈ f ⁻¹' Ω) :
    let C := connectedComponentIn (f ⁻¹' Ω) a
    ∃ q : frontier C → frontier Ω,
      (∀ x, (q x).val = f x.val) ∧ IsCoveringMap q ∧
      (∀ y, (q ⁻¹' {y}).Finite) ∧
      ∀ y, Nat.card ↥(q ⁻¹' {y}) = Nat.card {x : closure C // f x.val = y.val} := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let C := connectedComponentIn (f ⁻¹' Ω) a
  obtain ⟨_hCo, _hCc, _hCcompact, hCfront⟩ :=
    proper_preimage_component_closure_properties f hp Ω hΩ hcompact ha
  have hCΩ : MapsTo f C Ω := connectedComponentIn_subset _ _
  let q : frontier C → frontier Ω := fun x => ⟨f x.val, hCfront x.property⟩
  obtain ⟨_, hcover⟩ := proper_surface_component_regular_core_covering
    f hf ho hp Ω hΩ hboundary hfrontreg a ha (frontier Ω) frontier_subset_closure hfrontreg
  let e : frontier C ≃ₜ ↥(closure C ∩ f ⁻¹' frontier Ω) := {
    toFun := fun x => ⟨x.val, frontier_subset_closure x.property, hCfront x.property⟩
    invFun := fun x => ⟨x.val, x.property.1, by
      intro hi
      exact x.property.2.2 (hΩ.interior_eq.symm ▸ hCΩ (interior_subset hi))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hqcover : IsCoveringMap q := hcover.comp_homeomorph e
  have hqfin (y : frontier Ω) : (q ⁻¹' {y}).Finite := by
    have hfinite := finite_fibre_of_proper_open_holomorphic hp ho hf y.val
    apply (hfinite.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact congrArg Subtype.val hx
  have hqcard (y : frontier Ω) :
      Nat.card ↥(q ⁻¹' {y}) = Nat.card {x : closure C // f x.val = y.val} := by
    let ef : {x : closure C // f x.val = y.val} ≃ ↥(q ⁻¹' {y}) := {
      toFun := fun x => ⟨⟨x.val.val, x.val.property, by
        intro hi
        have hxΩ : f x.val.val ∈ Ω := hCΩ (interior_subset hi)
        have hyΩ : y.val ∈ Ω := Eq.mp
          (congrArg (fun z : N => z ∈ Ω) x.property) hxΩ
        exact y.property.2 (hΩ.interior_eq.symm ▸ hyΩ)⟩, Subtype.ext x.property⟩
      invFun := fun x => ⟨⟨x.val.val, frontier_subset_closure x.val.property⟩,
        congrArg (fun z : frontier Ω => z.val) x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Nat.card_congr ef).symm
  exact ⟨q, fun _ => rfl, hqcover, hqfin, hqcard⟩

/-- The actual boundary-component bound for the chosen connected source
closure, using its actual fibre degree on the target boundary. -/
theorem surface_component_boundary_components_bound
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : M) (ha : a ∈ f ⁻¹' Ω) (d : ℕ)
    (hdegree : ∀ y ∈ frontier Ω,
      Nat.card {x : closure (connectedComponentIn (f ⁻¹' Ω) a) // f x.val = y} = d) :
    Finite (ConnectedComponents (frontier (connectedComponentIn (f ⁻¹' Ω) a))) ∧
      Nat.card (ConnectedComponents (frontier (connectedComponentIn (f ⁻¹' Ω) a))) ≤
        d * Nat.card (ConnectedComponents (frontier Ω)) := by
  obtain ⟨q, _hval, hcover, hfin, hcard⟩ :=
    exists_surface_component_boundary_covering f hf ho hp Ω hΩ hcompact hboundary hfrontreg a ha
  let : ChartedSpace ℝ (frontier Ω) :=
    Classical.choice (exists_chartedSpace_frontier_of_boundary_halfplane_coordinates Ω hboundary)
  let : LocallyPathConnectedSpace (frontier Ω) :=
    ChartedSpace.locallyPathConnectedSpace ℝ (frontier Ω)
  let : Finite (ConnectedComponents (frontier Ω)) :=
    finite_frontier_components_of_compact_closure_halfplane_coordinates Ω hcompact hboundary
  exact covering_components_bound_of_finite_base_components q hcover hfin d
    (fun y => (hcard y).trans (hdegree y.val y.property))

#print axioms exists_surface_component_boundary_covering
#print axioms surface_component_boundary_components_bound
end MCWDClassification
