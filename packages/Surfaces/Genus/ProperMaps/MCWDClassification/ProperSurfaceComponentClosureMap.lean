module
public import MCWDClassification.SurfaceComponentClosureClopen
public import MCWDClassification.ProperSurfaceComponentRestriction
public import Mathlib.Topology.LocalAtTarget

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The map on one actual compact source-component closure is proper,
open, onto and finite-fibred as a map to the actual compact target closure.
No holomorphic structure on a surface with boundary is postulated. -/
theorem exists_surface_component_closure_proper_open_map
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : M) (ha : a ∈ f ⁻¹' Ω) :
    let C := connectedComponentIn (f ⁻¹' Ω) a
    ∃ hm : MapsTo f (closure C) (closure Ω),
      let p : closure C → closure Ω := fun x => ⟨f x.val, hm x.property⟩
      IsProperMap p ∧ IsOpenMap p ∧ Surjective p ∧
        ∀ y, (p ⁻¹' {y}).Finite := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let F := f ⁻¹' Ω
  let C := connectedComponentIn F a
  let P := f ⁻¹' closure Ω
  let S : Set P := (Subtype.val : P → M) ⁻¹' closure C
  obtain ⟨_hCo, _hCc, hCcompact, _hCfront⟩ :=
    proper_preimage_component_closure_properties f hp Ω hΩ hcompact ha
  have hm : MapsTo f (closure C) (closure Ω) := by
    apply closure_minimal
      ((connectedComponentIn_subset F a).trans (preimage_mono subset_closure))
    exact (hp.isCompact_preimage hcompact).isClosed
  let r : closure C → closure Ω := fun x => ⟨f x.val, hm x.property⟩
  have hpreboundary :=
    surface_preimage_boundary_halfplane_coordinates f hf ho Ω hboundary hfrontreg
  have hS : IsClopen S := by
    change IsClopen ((Subtype.val : ↥(f ⁻¹' closure Ω) → M) ⁻¹' closure C)
    rw [ho.preimage_closure_eq_closure_preimage hf.continuous]
    exact isClopen_component_closure_in_closure F
      (hΩ.preimage hf.continuous) a ha hpreboundary
  let e : S ≃ₜ closure C := {
    toFun := fun x => ⟨x.val.val, x.property⟩
    invFun := fun x => ⟨⟨x.val, hm x.property⟩, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hrp : IsProperMap r :=
    (isProperMap_restrictPreimage f hp (closure Ω)).comp
      (hS.isClosed.isClosedEmbedding_subtypeVal.isProperMap.comp e.symm.isProperMap)
  have hro : IsOpenMap r :=
    (ho.restrictPreimage (closure Ω)).comp
      (hS.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp e.symm.isOpenMap)
  have hCimage : f '' C = Ω :=
    proper_open_preimage_component_image f hp ho Ω hΩ hΩconn hcompact ha
  have hsubset : Ω ⊆ f '' closure C := by
    rw [← hCimage]
    exact image_mono subset_closure
  have hsurj : closure Ω ⊆ f '' closure C :=
    closure_minimal hsubset (hCcompact.image hf.continuous).isClosed
  have hrs : Surjective r := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hsurj y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hrfin (y : closure Ω) : (r ⁻¹' {y}).Finite := by
    have hfinite := finite_fibre_of_proper_open_holomorphic hp ho hf y.val
    apply (hfinite.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact congrArg Subtype.val hx
  exact ⟨hm, hrp, hro, hrs, hrfin⟩

#print axioms exists_surface_component_closure_proper_open_map
end MCWDClassification
