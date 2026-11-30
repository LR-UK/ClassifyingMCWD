module
public import MCWDClassification.CoordinateConnectedFibres

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Horizontal slices of any convex coordinate region are connected;
this includes the simultaneous rectangles used for compact leaf families. -/
theorem isPreconnected_im_fibre_inter_convex
    (S : Set ℂ) (hS : Convex ℝ S) (t : ℝ) :
    IsPreconnected ({z : ℂ | z.im = t} ∩ S) := by
  have he : {z : ℂ | z.im = t} = {z : ℂ | z.im ≤ t} ∩ {z : ℂ | t ≤ z.im} := by
    ext z
    change z.im = t ↔ z.im ≤ t ∧ t ≤ z.im
    exact le_antisymm_iff
  rw [he]
  exact (((convex_halfSpace_im_le t).inter (convex_halfSpace_im_ge t)).inter hS).isPreconnected

/-- An injective coordinate chart pulls a convex region back to a
neighbourhood with connected horizontal slices, simultaneously for all levels. -/
theorem isPreconnected_coordinate_fibre_of_convex
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set ℂ) (hS : Convex ℝ S) (hSt : S ⊆ e.target) (t : ℝ) :
    IsPreconnected ({x | (e x).im = t} ∩ (e.source ∩ e ⁻¹' S)) := by
  have heq : {x | (e x).im = t} ∩ (e.source ∩ e ⁻¹' S) =
      e.symm '' ({z : ℂ | z.im = t} ∩ S) := by
    ext x
    constructor
    · rintro ⟨him, hx, hs⟩
      exact ⟨e x, ⟨him, hs⟩, e.left_inv hx⟩
    · rintro ⟨w, ⟨him, hw⟩, rfl⟩
      have ht := hSt hw
      refine ⟨?_, e.map_target ht, ?_⟩
      · change (e (e.symm w)).im = t
        rw [e.right_inv ht]
        exact him
      · simpa only [mem_preimage, e.right_inv ht] using hw
  rw [heq]
  exact (isPreconnected_im_fibre_inter_convex S hS t).image e.symm
    (e.continuousOn_symm.mono (fun w hw => hSt hw.2))

end MCWDClassification
