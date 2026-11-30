module
public import MCWDClassification.ChartedCompactLeaves
public import MCWDClassification.JordanWholeLeaf

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/--Source: source/MCWD.pdf.                    
                                                                          -/
theorem eventually_jordan_translation_leaves
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (htrans : ∀ γ ∈ H, ∃ τ : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (τ : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      TauCeti.IsJordanCurve (levelComponent (u n) ((p n).projection z)) := by
  have h := eventually_compact_translation_leaves_with_real_charts
    p G hG hlim H Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ
    e he hne u hu K hK hr hrR hR hKr
  filter_upwards [h] with n hn
  intro z hz
  obtain ⟨_, β, hi, h0, h1, heq, _, hcharts⟩ := hn z hz
  have hclosed : (p n).projection (β 0) = (p n).projection (β 1) := by
    have hz0 : (0 : Icc (0 : ℝ) 1) = ⟨0, by simp⟩ := by
      apply Subtype.ext
      norm_num
    have hz1 : (1 : Icc (0 : ℝ) 1) = ⟨1, by simp⟩ := by
      apply Subtype.ext
      norm_num
    rw [hz0, hz1, h0, h1]
    exact ((e n).property z).symm
  obtain ⟨J, hJsub, hJ⟩ := projected_closed_injective_arc_contains_jordan_curve
    (p n) β hi hclosed
  have hJL : J ⊆ levelComponent (u n) ((p n).projection z) := heq ▸ hJsub
  have hwhole := jordan_subcurve_eq_leaf_of_real_slice_charts hJ hJL
    (isConnected_levelComponent (u n) ((p n).projection z)).isPreconnected hcharts
  exact hwhole ▸ hJ

end MCWDClassification

