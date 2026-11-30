module
public import MCWDClassification.BoundaryStripCoordinates
public import MCWDClassification.DiscBoundaryFixedPointAlternatives

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Conformal coordinates in which every element acts by a real translation.
Unlike ConformallyConjugateToTranslations, this does not assert that every
real translation occurs. Fullness is a separate closedness/discreteness step. -/
def HasConformalTranslationCoordinates (H : Subgroup DiscAut) (Ω : Set ℂ) : Prop :=
  ∃ φ ψ : ℂ → ℂ,
    AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ ψ Ω ∧
    MapsTo φ (ball (0 : ℂ) 1) Ω ∧ MapsTo ψ Ω (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z) ∧
    (∀ z ∈ Ω, φ (ψ z) = z) ∧
    (∀ e : H, ∃ t : ℝ, ∀ z : unitDisc, φ (e.val.val z : ℂ) = φ (z : ℂ) + (t : ℂ))

/-- The coordinate alternatives in Theorem 2.9, with commutativity and a
common boundary fixed point supplied explicitly. -/
theorem commuting_fixed_boundary_translation_coordinates (H : Subgroup DiscAut) (a : Circle)
    (hfix : ∀ e : H, discAutClosedMap e.val ⟨a, by simp⟩ = (a : ℂ))
    (hcomm : ∀ e f : H, Commute e.val f.val) :
    HasConformalTranslationCoordinates H translationHalfPlane ∨
      HasConformalTranslationCoordinates H (translationStrip Real.pi) := by
  rcases discGroup_boundaryCayley_translation_or_dilation H a hfix hcomm with h | ⟨x, h⟩
  · left
    exact ⟨boundaryCayley a, boundaryCayleyInv a,
      analyticOnNhd_boundaryCayley a, analyticOnNhd_boundaryCayleyInv a,
      boundaryCayley_mapsTo a, boundaryCayleyInv_mapsTo a,
      fun _ hz => boundaryCayleyInv_boundaryCayley a hz,
      fun _ hw => boundaryCayley_boundaryCayleyInv a hw, h⟩
  · right
    refine ⟨boundaryStrip a x, boundaryStripInv a x,
      analyticOnNhd_boundaryStrip a x, analyticOnNhd_boundaryStripInv a x,
      boundaryStrip_mapsTo a x, boundaryStripInv_mapsTo a x,
      fun _ hz => boundaryStripInv_boundaryStrip a x hz,
      fun _ hw => boundaryStrip_boundaryStripInv a x hw, ?_⟩
    intro e
    obtain ⟨s, hs, he⟩ := h e
    exact ⟨Real.log s, boundaryStrip_dilation_action e.val a x s hs he⟩

/-- A nontrivial commuting closed group acting freely on the disc admits one
of the two translation coordinates. No common fixed point is assumed here. -/
theorem commuting_free_group_translation_coordinates (H : ClosedSubgroup DiscAut)
    (hf : ∀ e : H, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z)
    (hc : ∀ e f : H, Commute e.val f.val)
    (hn : ∃ e : H, e ≠ 1) :
    HasConformalTranslationCoordinates H.toSubgroup translationHalfPlane ∨
      HasConformalTranslationCoordinates H.toSubgroup (translationStrip Real.pi) := by
  obtain ⟨a, ha, hfix⟩ := exists_common_boundary_fixed_point_of_commute H hf hc hn
  let b : Circle := ⟨(a : ℂ), mem_sphere_zero_iff_norm.mpr ha⟩
  apply commuting_fixed_boundary_translation_coordinates H.toSubgroup b
  · intro e
    exact congrArg (fun z : ClosedDisc => (z : ℂ)) (hfix e)
  · exact hc
end MCWDClassification



