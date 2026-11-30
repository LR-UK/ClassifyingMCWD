module
public import MCWDClassification.ClosedHalfSpaceCharts

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- An actual ambient partial coordinate representing a closed subspace
by a coordinate inequality restricts to a half-space chart on that same
subspace. Unlike the earlier planar wrapper, the ambient space is general
and the coordinate need only be a partial homeomorphism. -/
theorem exists_halfspace_chart_of_ambient_partial_coordinate
    {X : Type*} [TopologicalSpace X] (S : Set X)
    (q : OpenPartialHomeomorph X Schoenflies.Plane)
    (hS : ∀ x ∈ q.source, x ∈ S ↔ 0 ≤ q x 0)
    (p : S) (hp : p.val ∈ q.source) :
    ∃ e : OpenPartialHomeomorph S (EuclideanHalfSpace 2),
      p ∈ e.source ∧ (e p).val = q p := by
  let W : Set S := {x | x.val ∈ q.source}
  let T : Set (EuclideanHalfSpace 2) := {x | x.val ∈ q.target}
  have hW : IsOpen W := q.open_source.preimage continuous_subtype_val
  have hT : IsOpen T := q.open_target.preimage continuous_subtype_val
  have hInvS (w : T) : q.symm w.val.val ∈ S := by
    apply (hS _ (q.map_target w.property)).mpr
    rw [q.right_inv w.property]
    exact w.val.property
  let h : W ≃ₜ T := {
    toFun := fun x => ⟨⟨q x.val.val, (hS _ x.property).mp x.val.property⟩,
      q.map_source x.property⟩
    invFun := fun w => ⟨⟨q.symm w.val.val, hInvS w⟩, q.map_target w.property⟩
    left_inv := fun x => Subtype.ext (Subtype.ext (q.left_inv x.property))
    right_inv := fun w => Subtype.ext (Subtype.ext (q.right_inv w.property))
    continuous_toFun := ((q.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)).subtype_mk _).subtype_mk _
    continuous_invFun := ((q.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun w => w.property)).subtype_mk _).subtype_mk _ }
  obtain ⟨e, hpe, he⟩ := exists_partial_chart_of_open_region_homeomorph hW hT h hp
  refine ⟨e, hpe, ?_⟩
  exact congrArg (fun w : EuclideanHalfSpace 2 => w.val) (he ⟨p, hp⟩)

/-- Assemble actual local ambient half-space coordinates into a half-space
atlas on the specified subspace. This is only the chart assembly: the
local coordinates themselves must still be constructed in each application. -/
theorem exists_chartedSpace_of_ambient_partial_halfspace_coordinates
    {X : Type*} [TopologicalSpace X] (S : Set X)
    (h : ∀ p : S, ∃ q : OpenPartialHomeomorph X Schoenflies.Plane,
      p.val ∈ q.source ∧ ∀ x ∈ q.source, x ∈ S ↔ 0 ≤ q x 0) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) S) := by
  classical
  have hc : ∀ p : S, ∃ e : OpenPartialHomeomorph S (EuclideanHalfSpace 2),
      p ∈ e.source := by
    intro p
    obtain ⟨q, hp, hq⟩ := h p
    obtain ⟨e, he, _⟩ := exists_halfspace_chart_of_ambient_partial_coordinate S q hq p hp
    exact ⟨e, he⟩
  choose e he using hc
  exact ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun p => mem_range_self p }⟩

#print axioms exists_halfspace_chart_of_ambient_partial_coordinate
#print axioms exists_chartedSpace_of_ambient_partial_halfspace_coordinates
end MCWDClassification
