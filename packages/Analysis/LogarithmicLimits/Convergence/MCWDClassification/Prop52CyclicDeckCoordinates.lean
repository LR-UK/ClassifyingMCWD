module
public import MCWDClassification.CommutingTranslationCoordinates
public import MCWDClassification.DiscBoundaryFixedPointExistence
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Every actual nonidentity deck return has the full-disc strip or
half-plane coordinates used in Proposition 5.2. This is an application of
the already checked cyclic/commuting Möbius classification, with its
boundary fixed point derived from freeness. -/
theorem prop52_cyclic_deck_translation_coordinate_models
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (γ : discDeckGroup p) (hne : γ ≠ 1) :
    HasConformalTranslationCoordinates (Subgroup.zpowers γ.val) translationHalfPlane ∨
      HasConformalTranslationCoordinates (Subgroup.zpowers γ.val) (translationStrip Real.pi) := by
  have hfree : ∀ a : unitDisc, γ.val.val a ≠ a := discDeckGroup_fixed_point_free p γ hne
  obtain ⟨a, ha⟩ := exists_discBoundaryFixedPoint_of_no_interior_fixed_point γ.val hfree
  let b : Circle := ⟨(a : ℂ), mem_sphere_zero_iff_norm.mpr ha.1⟩
  let K : Subgroup DiscAut :=
    (MulAction.stabilizer (ClosedDisc ≃ₜ ClosedDisc) a).comap discAutClosedHomeomorphHom
  have hγK : γ.val ∈ K := ha.2
  have hsub : Subgroup.zpowers γ.val ≤ K := Subgroup.zpowers_le.mpr hγK
  apply commuting_fixed_boundary_translation_coordinates (Subgroup.zpowers γ.val) b
  · intro e
    have hfix : discAutClosedSelfMap e.val a = a := hsub e.property
    exact congrArg (fun x : ClosedDisc => (x : ℂ)) hfix
  · intro e f
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp e.property
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp f.property
    rw [← hm, ← hn]
    exact (Commute.refl γ.val).zpow_zpow m n

end MCWDClassification