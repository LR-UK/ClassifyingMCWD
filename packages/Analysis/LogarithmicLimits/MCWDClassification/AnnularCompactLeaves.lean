module
public import MCWDClassification.AnnularProjectedWholeLeaves

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Constructed joining arcs project onto compact whole level components,
uniformly for starting points in a compact disc region. This combines the
arc construction with the whole-leaf step at original lines 912--918;
the circle and annulus conclusions are not part of this statement. -/
theorem eventually_compact_translation_leaves
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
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
      IsCompact (levelComponent (u n) ((p n).projection z)) ∧
      ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
        β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = (e n).val.val z ∧
        (p n).projection '' range β = levelComponent (u n) ((p n).projection z) := by
  have hφi : InjOn φ (ball (0 : ℂ) 1) := by
    intro z hz w hw heq
    exact (hl z hz).symm.trans ((congrArg ψ heq).trans (hl w hw))
  have hfree : ∀ᶠ n in atTop, ∀ z : unitDisc, (e n).val.val z ≠ z :=
    hne.mono (fun n hn z => discDeckGroup_fixed_point_free (p n) (e n) hn z)
  have hlevel : ∀ᶠ n in atTop, ∀ z : unitDisc,
      (φ (G n z : ℂ)).im = (φ (G n ((e n).val.val z) : ℂ)).im :=
    Eventually.of_forall (fun n z => imaginary_level_eq_of_translation_equivariance
      H φ htrans (G n) (e n).val (Ψ n (e n)) (hΨ n (e n)) z)
  have harcs := eventually_annular_coordinate_arcs G hG hlim (fun n => (e n).val) he
    hfree Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright Complex.imCLM.toLinearMap
    hlevel K hK hr hrR hR hKr
  have hwhole := eventually_projected_deck_arcs_eq_levelComponent
    p G hG hlim H φ hφ hφi htrans Ψ hΨ e he u hu hR
  filter_upwards [harcs, hwhole] with n ha hw
  intro z hz
  obtain ⟨β, hi, h0, h1, hb, hlev, _⟩ := ha z hz
  have heq := hw z β hi h0 h1 hb hlev
  refine ⟨?_, β, hi, h0, h1, heq⟩
  rw [← heq]
  exact (isCompact_range β.continuous).image (p n).holomorphic.continuous

end MCWDClassification
