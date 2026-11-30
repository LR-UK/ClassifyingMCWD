module
public import MCWDClassification.ConnectedLeafLevelRelations
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Horizontal slices of a complex disc are preconnected. -/
theorem isPreconnected_im_fibre_ball (b : ℂ) (r t : ℝ) :
    IsPreconnected ({z : ℂ | z.im = t} ∩ ball b r) := by
  have he : {z : ℂ | z.im = t} = {z : ℂ | z.im ≤ t} ∩ {z : ℂ | t ≤ z.im} := by
    ext z
    change z.im = t ↔ z.im ≤ t ∧ t ≤ z.im
    constructor
    · intro h; exact ⟨h.le, h.ge⟩
    · rintro ⟨h₁, h₂⟩; exact le_antisymm h₁ h₂
  rw [he]
  exact (((convex_halfSpace_im_le t).inter
    (convex_halfSpace_im_ge t)).inter (convex_ball b r)).isPreconnected

/-- Pulling a coordinate disc back through a local homeomorphism gives
connected restricted imaginary-coordinate fibres. This is the topological
part of the regular-coordinate neighbourhood used in harmonic uniqueness. -/
theorem isPreconnected_coordinate_fibre
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (b : ℂ) (r : ℝ) (hball : ball b r ⊆ e.target) (t : ℝ) :
    IsPreconnected ({x | (e x).im = t} ∩ (e.source ∩ e ⁻¹' ball b r)) := by
  have heq : {x | (e x).im = t} ∩ (e.source ∩ e ⁻¹' ball b r) =
      e.symm '' ({z : ℂ | z.im = t} ∩ ball b r) := by
    ext x
    constructor
    · rintro ⟨him, hx, hb⟩
      exact ⟨e x, ⟨him, hb⟩, e.left_inv hx⟩
    · rintro ⟨w, ⟨him, hw⟩, rfl⟩
      have ht := hball hw
      refine ⟨?_, e.map_target ht, ?_⟩
      · change (e (e.symm w)).im = t
        rw [e.right_inv ht]
        exact him
      · simpa only [mem_preimage, e.right_inv ht] using hw
  rw [heq]
  exact (isPreconnected_im_fibre_ball b r t).image e.symm
    (e.continuousOn_symm.mono (fun w hw => hball hw.2))

/-- Every point of a local coordinate domain has an open neighbourhood
whose imaginary-coordinate fibres are preconnected. -/
theorem exists_coordinate_neighbourhood_connected_fibres
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (z : X) (hz : z ∈ e.source) :
    ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ V ⊆ e.source ∧
      ∀ x, IsPreconnected ({y | (e y).im = (e x).im} ∩ V) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) (e.map_source hz)
  refine ⟨e.source ∩ e ⁻¹' ball (e z) r,
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball,
    ⟨hz, ?_⟩, inter_subset_left, ?_⟩
  · exact mem_ball_self hr
  · intro x
    exact isPreconnected_coordinate_fibre e (e z) r hball (e x).im
end MCWDClassification



