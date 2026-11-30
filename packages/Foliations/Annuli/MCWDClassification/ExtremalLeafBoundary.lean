module
public import MCWDClassification.DescendedLeafInterior
public import MCWDClassification.FoliationSaturation

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The imaginary coordinate of a nonconstant holomorphic disc potential
is open downstairs: openness descends through the universal covering. -/
theorem descended_imaginary_coordinate_isOpenMap
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ a, h a = c)
    (u : M → ℝ) (hu : ∀ a, u (p.projection a) = (h a).im) :
    IsOpenMap u := by
  apply IsOpenMap.of_comp p.holomorphic.continuous p.surjective
  have heq : u ∘ p.projection = fun a => (h a).im := funext hu
  rw [heq]
  exact Complex.isOpenMap_im.comp (disc_nonconstant_potential_isOpenMap h hh hn)

/-- An endpoint of the coordinate interval cannot occur in the interior
of a set when the coordinate is open. -/
theorem mem_frontier_of_coordinate_endpoint
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (hu : IsOpenMap u)
    (A : Set X) {a b : ℝ} (him : u '' A = Icc a b)
    {x : X} (hx : x ∈ A) (he : u x = a ∨ u x = b) : x ∈ frontier A := by
  refine ⟨subset_closure hx, ?_⟩
  intro hxi
  have hi : u x ∈ interior (u '' A) := hu.image_interior_subset A ⟨x, hxi, rfl⟩
  rw [him, interior_Icc] at hi
  rcases he with he | he
  · exact (ne_of_gt hi.1) he
  · exact (ne_of_lt hi.2) he

/-- Every point on an extremal leaf lies in the boundary of its leaf union.
This is an inclusion, not a classification of all boundary components. -/
theorem extremal_leaf_subset_frontier_saturation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (u : M → ℝ) (hu : IsOpenMap u)
    (hconst : ∀ x y, y ∈ D.leaf x → u y = u x)
    (K : Set M) {a b : ℝ} (him : u '' D.saturation K = Icc a b)
    {x : M} (hx : x ∈ K) (he : u x = a ∨ u x = b) :
    D.leaf x ⊆ frontier (D.saturation K) := by
  intro y hy
  apply mem_frontier_of_coordinate_endpoint u hu (D.saturation K) him ⟨x, hx, hy⟩
  simpa only [hconst x y hy] using he

end MCWDClassification

