module
public import MCWDClassification.TwoSidedCurveComponents
public import MCWDClassification.RegularCoordinateCurvePlaques
public import MCWDClassification.SurfaceEnds

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Every regular Jordan level leaf on a genus-zero Riemann surface has
exactly two complementary connected components. Regularity supplies the
local plaques through proved harmonic potentials, and genus zero supplies
separation through the classical embedded-circle convention. -/
theorem regular_harmonic_jordan_leaf_has_two_components
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [LocallyConnectedSpace M] [PreconnectedSpace M]
    (hgenus : SurfaceGenusZero M) (u : M → ℝ) (a : M)
    (hJ : TauCeti.IsJordanCurve (levelComponent u a))
    (hh : ∀ x ∈ levelComponent u a, RiemannDynamics.MHarmonicAt u x)
    (hr : ∀ x ∈ levelComponent u a,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∃ p ∈ (levelComponent u a)ᶜ, ∃ q ∈ (levelComponent u a)ᶜ,
      connectedComponentIn (levelComponent u a)ᶜ p ≠
        connectedComponentIn (levelComponent u a)ᶜ q ∧
      (levelComponent u a)ᶜ = connectedComponentIn (levelComponent u a)ᶜ p ∪
        connectedComponentIn (levelComponent u a)ᶜ q := by
  apply exists_two_components_of_genusZero_and_plaques hgenus hJ
  intro x hx
  have heq := levelComponent_eq_of_mem u hx
  rw [heq]
  exact nonempty_twoSidedCurvePlaque_regular_surface_harmonic u x (hh x hx) (hr x hx)

/-- Once a complementary component separates one point of a connected set
from an end component, it separates the whole set. This transfers the
finite-family separator to intrinsic ends without any planar embedding. -/
theorem SurfaceEnd.disjoint_connected_set_of_component_separator
    {X : Type*} [TopologicalSpace X] (e : SurfaceEnd X)
    (C K : Set X) (hc : IsCompact C) (hK : IsConnected K)
    (hKC : Disjoint K C) {p q : X} (hp : p ∈ K) (hq : q ∈ e.region C hc)
    (hsep : q ∉ connectedComponentIn Cᶜ p) : Disjoint K (e.region C hc) := by
  have hKC' : K ⊆ Cᶜ := fun x hx => fun hxC => disjoint_left.mp hKC hx hxC
  have hcompK : K ⊆ connectedComponentIn Cᶜ p :=
    hK.isPreconnected.subset_connectedComponentIn hp hKC'
  have hEq := e.region_eq_component C hc hq
  apply disjoint_left.mpr
  intro x hxK hxE
  have hxP := hcompK hxK
  have hxQ : x ∈ connectedComponentIn Cᶜ q := hEq ▸ hxE
  have he : connectedComponentIn Cᶜ p = connectedComponentIn Cᶜ q :=
    (connectedComponentIn_eq hxP).trans (connectedComponentIn_eq hxQ).symm
  exact hsep (he.symm ▸ mem_connectedComponentIn (e.region_subset_compl C hc hq))

end MCWDClassification
