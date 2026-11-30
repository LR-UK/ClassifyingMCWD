module
public import MCWDClassification.GivenCoordinateFullness
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
open Set Metric
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Concrete coordinate data retained by the model classification, including
the chosen formula and both directions of the translation action. -/
structure TranslationModelData (H : ClosedSubgroup DiscAut) where
  domain : Set ℂ
  coordinate : ℂ → ℂ
  inverse : ℂ → ℂ
  convex : Convex ℝ domain
  analytic : AnalyticOnNhd ℂ coordinate (ball (0 : ℂ) 1)
  inverse_analytic : AnalyticOnNhd ℂ inverse domain
  mapsTo : MapsTo coordinate (ball (0 : ℂ) 1) domain
  inverse_mapsTo : MapsTo inverse domain (ball (0 : ℂ) 1)
  left_inverse : ∀ z ∈ ball (0 : ℂ) 1, inverse (coordinate z) = z
  right_inverse : ∀ w ∈ domain, coordinate (inverse w) = w
  model : (∃ q : Circle, coordinate = boundaryCayley q) ∨
    ∃ (q : Circle) (r : ℝ), coordinate = boundaryStrip q r
  action : ∀ e : H, ∃ t : ℝ, ∀ z : unitDisc,
    coordinate (e.val.val z : ℂ) = coordinate (z : ℂ) + (t : ℂ)
  full : ∀ t : ℝ, ∃ e : H, ∀ z : unitDisc,
    coordinate (e.val.val z : ℂ) = coordinate (z : ℂ) + (t : ℂ)

/-- The explicit model data from freeness, commutativity and nondiscreteness.
Commutativity remains an upstream classification obligation. -/
theorem nonempty_translationModelData_of_commute (H : ClosedSubgroup DiscAut)
    (hf : ∀ e : H, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z)
    (hc : ∀ e f : H, Commute e.val f.val)
    (hn : ¬ DiscreteTopology H) : Nonempty (TranslationModelData H) := by
  classical
  have hnontriv : ∃ e : H, e ≠ 1 := by
    by_contra h
    push Not at h
    have : Subsingleton H := ⟨fun e f => (h e).trans (h f).symm⟩
    exact hn inferInstance
  obtain ⟨a, ha, hfix⟩ := exists_common_boundary_fixed_point_of_commute H hf hc hnontriv
  let q : Circle := ⟨(a : ℂ), mem_sphere_zero_iff_norm.mpr ha⟩
  have hq : ∀ e : H, discAutClosedMap e.val ⟨q, by simp⟩ = (q : ℂ) := by
    intro e
    exact congrArg (fun z : ClosedDisc => (z : ℂ)) (hfix e)
  rcases discGroup_boundaryCayley_translation_or_dilation H.toSubgroup q hq hc with h | ⟨r, h⟩
  · have ht : ∀ (t : ℝ) w, w ∈ translationHalfPlane → w + (t : ℂ) ∈ translationHalfPlane := by
      intro t w hw
      simpa [translationHalfPlane] using hw
    refine ⟨⟨translationHalfPlane, boundaryCayley q, boundaryCayleyInv q,
      convex_halfSpace_im_gt 0, analyticOnNhd_boundaryCayley q,
      analyticOnNhd_boundaryCayleyInv q, boundaryCayley_mapsTo q,
      boundaryCayleyInv_mapsTo q, (fun _ hz => boundaryCayleyInv_boundaryCayley q hz),
      (fun _ hw => boundaryCayley_boundaryCayleyInv q hw), Or.inl ⟨q, rfl⟩, h, ?_⟩⟩
    exact full_translation_action_in_given_coordinates H _ _ _
      (analyticOnNhd_boundaryCayley q) (analyticOnNhd_boundaryCayleyInv q)
      (boundaryCayley_mapsTo q) (boundaryCayleyInv_mapsTo q)
      (fun _ hz => boundaryCayleyInv_boundaryCayley q hz)
      (fun _ hw => boundaryCayley_boundaryCayleyInv q hw) ht h hn
  · have hg : ∀ e : H, ∃ t : ℝ, ∀ z : unitDisc,
        boundaryStrip q r (e.val.val z : ℂ) = boundaryStrip q r (z : ℂ) + (t : ℂ) := by
      intro e
      obtain ⟨s, hs, he⟩ := h e
      exact ⟨Real.log s, boundaryStrip_dilation_action e.val q r s hs he⟩
    have ht : ∀ (t : ℝ) w, w ∈ translationStrip Real.pi → w + (t : ℂ) ∈ translationStrip Real.pi := by
      intro t w hw
      simpa [translationStrip] using hw
    refine ⟨⟨translationStrip Real.pi, boundaryStrip q r, boundaryStripInv q r,
      (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi),
      analyticOnNhd_boundaryStrip q r, analyticOnNhd_boundaryStripInv q r,
      boundaryStrip_mapsTo q r, boundaryStripInv_mapsTo q r,
      (fun _ hz => boundaryStripInv_boundaryStrip q r hz),
      (fun _ hw => boundaryStrip_boundaryStripInv q r hw), Or.inr ⟨q, r, rfl⟩, hg, ?_⟩⟩
    exact full_translation_action_in_given_coordinates H _ _ _
      (analyticOnNhd_boundaryStrip q r) (analyticOnNhd_boundaryStripInv q r)
      (boundaryStrip_mapsTo q r) (boundaryStripInv_mapsTo q r)
      (fun _ hz => boundaryStripInv_boundaryStrip q r hz)
      (fun _ hw => boundaryStrip_boundaryStripInv q r hw) ht hg hn

end MCWDClassification
