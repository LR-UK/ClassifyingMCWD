module
public import MCWDClassification.Prop52RadialCoreCircle

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Normalizing by the actual nonzero base radius maps the unit circle
exactly onto the central-radius circle, including its complex phase. -/
theorem prop52_mul_unit_sphere_image (a : ℂ) (ha : a ≠ 0) :
    (fun ζ : ℂ => a * ζ) '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) ‖a‖ := by
  ext w
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp hζ, mul_one]
  · intro hw
    have hnorm : ‖w‖ = ‖a‖ := mem_sphere_zero_iff_norm.mp hw
    refine ⟨w / a, ?_, mul_div_cancel₀ w ha⟩
    rw [mem_sphere_zero_iff_norm, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr ha)]
end MCWDClassification

namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The source separation condition(c) gives the ACTUAL fixed-unit-circle
hull separation for the normalized inverse-plane annulus embeddings. The
central circle is proved to be the SAME marked contracting leaf, using the
existing exhausting-arc result and the actual radial coordinate law. -/
theorem prop52_eventual_normalized_radial_circle_separates_zero
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, ∀ (B : TopologicalSpace.Opens (F.U (n + A.cutoff)))
      (ha : F.orbit z (n + A.cutoff) ∈ B) (l r k ρ : ℝ), 0 < k →
      (B : Set (F.U (n + A.cutoff))) = connectedComponentIn
        ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) →
      ∀ e : OpenPartialHomeomorph B ℂ, e.source = univ →
        e.target = {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1} →
        (∀ x : B, ‖e x‖ = Real.exp (-k * (u (n + A.cutoff) x - l))) →
        (0 : ℂ) ∈ prop52BoundedSide
          ((fun ζ : ℂ => N.embedding (n + A.cutoff)
            (e.symm (e ⟨F.orbit z (n + A.cutoff), ha⟩ * ζ))) '' sphere (0 : ℂ) 1) := by
  have hleaf := A.prop52_eventually_base_leaf_eq_height_component u hu D hD
  have hsep := (tendsto_add_atTop_nat A.cutoff).eventually N.base_separation
  filter_upwards [hleaf, hsep] with n hn hs
  intro B ha l r k ρ hk hB e heS heT heNorm
  let a : B := ⟨F.orbit z (n + A.cutoff), ha⟩
  have hcircle := prop52_radial_core_circle_eq_height_component B (u (n + A.cutoff))
    a l r k ρ hk hB e heS heT heNorm
  have hnonzero : e a ≠ 0 := norm_pos_iff.mp (by rw [heNorm]; exact Real.exp_pos _)
  have hImage :
      (fun ζ : ℂ => N.embedding (n + A.cutoff) (e.symm (e a * ζ))) '' sphere (0 : ℂ) 1 =
        N.embedding (n + A.cutoff) '' (D (n + A.cutoff)).leaf (F.orbit z (n + A.cutoff)) := by
    rw [hn, hcircle, image_image]
    rw [← prop52_mul_unit_sphere_image (e a) hnonzero, image_image]
  rw [hImage]
  exact hs
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

