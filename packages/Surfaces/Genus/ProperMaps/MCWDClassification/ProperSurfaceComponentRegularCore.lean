module
public import MCWDClassification.SurfaceComponentClosureClopen
public import MCWDClassification.ProperCoveringClopenRestriction
public import MCWDClassification.ProperSurfaceComponentRestriction
public import MCWDClassification.ProperSurfaceRegularCoreCovering

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
open scoped Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- The regular compact-core covering can be restricted to the actual
closure of one connected source component. Its properness and covering
property are conclusions, using the constructed clopen closure. -/
theorem proper_surface_component_regular_core_covering
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω)
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : M) (ha : a ∈ f ⁻¹' Ω)
    (K : Set N) (hK : K ⊆ closure Ω)
    (hreg : ∀ x, f x ∈ K →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    let C := connectedComponentIn (f ⁻¹' Ω) a
    let p : ↥(closure C ∩ f ⁻¹' K) → K := fun x => ⟨f x.val, x.property.2⟩
    IsProperMap p ∧ IsCoveringMap p := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let F := f ⁻¹' Ω
  let C := connectedComponentIn F a
  let P := f ⁻¹' closure Ω
  let E := f ⁻¹' K
  let S : Set E := (Subtype.val : E → M) ⁻¹' closure C
  let j : E → P := Set.inclusion (preimage_mono hK)
  have hpreboundary :=
    surface_preimage_boundary_halfplane_coordinates f hf ho Ω hboundary hfrontreg
  have hclopen : IsClopen ((Subtype.val : P → M) ⁻¹' closure C) := by
    change IsClopen ((Subtype.val : ↥(f ⁻¹' closure Ω) → M) ⁻¹' closure C)
    rw [ho.preimage_closure_eq_closure_preimage hf.continuous]
    exact isClopen_component_closure_in_closure F (hΩ.preimage hf.continuous) a ha hpreboundary
  have hj : Continuous j := continuous_inclusion (preimage_mono hK)
  have hS : IsClopen S := hclopen.preimage hj
  let p := K.restrictPreimage f
  have hpcov : IsCoveringMap p :=
    isCoveringMap_restrictPreimage_surface_regular_set f hf ho hp K hreg
  have hpproper : IsProperMap p := isProperMap_restrictPreimage f hp K
  have hpfin (y : K) : (p ⁻¹' {y}).Finite := by
    have hfinite := finite_fibre_of_proper_open_holomorphic hp ho hf y.val
    apply (hfinite.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact congrArg Subtype.val hx
  obtain ⟨hproper, hcover⟩ :=
    proper_covering_clopen_source_restriction p hpcov hpproper hpfin S hS
  let e : S ≃ₜ ↥(closure C ∩ f ⁻¹' K) := {
    toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hpr := hproper.comp e.symm.isClosedEmbedding.isProperMap
  have hcv := hcover.comp_homeomorph e.symm
  exact ⟨hpr, hcv⟩

/-- On a supplied actual compact connected regular target core, the
chosen actual connected source component closure has its own degree and
Euler formula. The degree need not equal the degree of the full preimage. -/
theorem proper_surface_component_regular_core_euler
    (k : Type) [Field k] {M N : Type}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω)
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : M) (ha : a ∈ f ⁻¹' Ω)
    (K : Set N) (hK : K ⊆ closure Ω)
    [CompactSpace K] [ConnectedSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 K]
    (hreg : ∀ x, f x ∈ K →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    let C := connectedComponentIn (f ⁻¹' Ω) a
    let p : ↥(closure C ∩ f ⁻¹' K) → K := fun x => ⟨f x.val, x.property.2⟩
    ∃ d : ℕ, (∀ y, Nat.card {x // p x = y} = d) ∧
      finiteHomologyType k (TopCat.of K) ∧
      finiteHomologyType k (TopCat.of ↥(closure C ∩ f ⁻¹' K)) ∧
      eulerChar k (TopCat.of ↥(closure C ∩ f ⁻¹' K)) =
        (d : ℤ) * eulerChar k (TopCat.of K) := by
  let C := connectedComponentIn (f ⁻¹' Ω) a
  let p : ↥(closure C ∩ f ⁻¹' K) → K := fun x => ⟨f x.val, x.property.2⟩
  obtain ⟨_, hcover⟩ :=
    proper_surface_component_regular_core_covering f hf ho hp Ω hΩ hboundary hfrontreg a ha K hK hreg
  have hfin (y : K) : (p ⁻¹' {y}).Finite := by
    have hfinite := finite_fibre_of_proper_open_holomorphic hp ho hf y.val
    apply (hfinite.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact congrArg Subtype.val hx
  exact finite_covering_euler_compact_bordered_surface_exists_degree k p hcover hfin

#print axioms proper_surface_component_regular_core_covering
#print axioms proper_surface_component_regular_core_euler
end MCWDClassification
