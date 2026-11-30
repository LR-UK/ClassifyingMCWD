module
public import MCWDClassification.PlaneDomainHyperbolicity
public import BoundedWanderingDomains.Surfaces.UniformizationBridge
public import Mathlib.Tactic

@[expose] public section
open Set Filter Topology Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Existing two-omitted-point uniformisation supplies an actual disc
cover of every connected plane domain omitting an ordinary ball. The two
omitted points are constructed inside that ball, not extra data. -/
theorem nonempty_discCover_of_plane_omitted_ball
    (D : TopologicalSpace.Opens ℂ) [ConnectedSpace D]
    (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ w ∈ (D : Set ℂ), δ ≤ ‖w-a‖) : Nonempty (DiscCover D) := by
  let b : ℂ := a + (δ/2 : ℝ)
  have hab : a ≠ b := by
    intro h
    have hh : ((δ/2 : ℝ) : ℂ) = 0 := by
      dsimp [b] at h
      linear_combination -h
    have hr : δ/2 = 0 := by exact_mod_cast hh
    linarith
  have ha : a ∉ (D : Set ℂ) := by
    intro h
    have hh := hsep a h
    simp only [sub_self, norm_zero] at hh
    linarith
  have hb : b ∉ (D : Set ℂ) := by
    intro h
    have hh := hsep b h
    have he : ‖b-a‖ = δ/2 := by
      rw [show b-a = ((δ/2 : ℝ) : ℂ) by dsimp [b]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    rw [he] at hh
    linarith
  exact nonempty_discCover_of_isHyperbolic
    (isHyperbolic_planeDomain_of_two_omitted D hab ha hb)

end MCWDClassification
