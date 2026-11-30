module
public import MCWDClassification.AnnularActualArcContainment

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The joining segments lie in the image of the actual limit map on a
compact disc where it is injective (Theorem 4.7, lines 912--915). -/
theorem annular_segments_in_limit_map_image
    (G : ℕ → unitDisc → unitDisc)
    (hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, InjOn (G n) {z : unitDisc | ‖(z : ℂ)‖ ≤ R} ∧
      ∀ z ∈ K, ψ '' segment ℝ (φ (G n z : ℂ))
        (φ (G n ((e n).val z) : ℂ)) ⊆
        (fun a : unitDisc => (G n a : ℂ)) '' {a : unitDisc | ‖(a : ℂ)‖ ≤ R} := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun a => (G n a : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hhol n))
  have ht : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hG).congr_right
    intro x hx
    exact planeExtension_coe (fun a : unitDisc => (a : ℂ)) ⟨x, hx⟩
  filter_upwards [annular_actual_segments_in_injective_image G hG e he Ω hΩ φ ψ
    hφ hψ hmφ hl K hK g hg ht hr hrR hR hKr] with n hn
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    apply Subtype.ext
    apply hn.1 (mem_closedBall_zero_iff.mpr ha) (mem_closedBall_zero_iff.mpr hb)
    simpa only [g, planeExtension_coe] using congrArg (fun a : unitDisc => (a : ℂ)) hab
  · intro z hz w hw
    obtain ⟨a, ha, haw⟩ := hn.2 z hz hw
    have haR : ‖a‖ ≤ R := mem_closedBall_zero_iff.mp ha
    have haD : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (haR.trans_lt hR)
    refine ⟨⟨a, haD⟩, haR, ?_⟩
    exact (planeExtension_coe (fun b => (G n b : ℂ)) (⟨a, haD⟩ : unitDisc)).symm.trans haw

end MCWDClassification

