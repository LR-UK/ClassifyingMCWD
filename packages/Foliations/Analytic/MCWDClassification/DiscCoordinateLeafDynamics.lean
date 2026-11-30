module
public import MCWDClassification.DiscLeafMovingPoints
public import MCWDClassification.DiscLocallyUniformConvergence

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The near-identity leaf argument for the actual holomorphic disc maps.
Plane extensions are used only internally to apply the compact estimates. -/
theorem disc_limit_equal_coordinate_eventually_same_leaf
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (x y : ℕ → unitDisc) (a b : unitDisc)
    (hφa : φ a ∈ Ω) (hφb : φ b ∈ Ω)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hxa : ∀ᶠ n in atTop, G n (x n) = a)
    (hyb : ∀ᶠ n in atTop, G n (y n) = b)
    (heq : ℓ (φ a) = ℓ (φ b)) :
    ∀ᶠ n in atTop, y n ∈ levelComponent (fun z : unitDisc => ℓ (φ (G n z))) (x n) := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun z => (G n z : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hG n))
  have hgp : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hlim).congr_right
    intro z hz
    exact planeExtension_coe (fun u : unitDisc => (u : ℂ)) ⟨z, hz⟩
  have hax : ∀ᶠ n in atTop, g n (x n) = (a : ℂ) := by
    filter_upwards [hxa] with n hn
    simp only [g, planeExtension_coe, hn]
  have hby : ∀ᶠ n in atTop, g n (y n) = (b : ℂ) := by
    filter_upwards [hyb] with n hn
    simp only [g, planeExtension_coe, hn]
  have h := eventually_same_disc_leaf_of_translation_coordinate g hg hgp
    Ω hΩ φ ψ hψ hmψ hl hr ℓ x y a b hφa hφb hx hy hax hby heq
  simpa only [g, planeExtension_coe] using h

/-- The projected-leaf formula transfers the eventual disc leaf conclusion
to the surface foliations, allowing a different surface at every time. -/
theorem eventually_same_projected_leaf_of_disc_leaves
    (F : HyperbolicSystem) (p : ∀ n, DiscCover (F.U n))
    (C : ∀ n, SingularAnalyticFoliation (F.U n)) (u : ℕ → unitDisc → ℝ)
    (hleaf : ∀ n a, (C n).leaf ((p n).projection a) =
      (p n).projection '' levelComponent (u n) a)
    (x y : ℕ → unitDisc)
    (h : ∀ᶠ n in atTop, y n ∈ levelComponent (u n) (x n)) :
    ∀ᶠ n in atTop, (p n).projection (y n) ∈ (C n).leaf ((p n).projection (x n)) := by
  filter_upwards [h] with n hn
  rw [hleaf n (x n)]
  exact ⟨y n, hn, rfl⟩

end MCWDClassification
