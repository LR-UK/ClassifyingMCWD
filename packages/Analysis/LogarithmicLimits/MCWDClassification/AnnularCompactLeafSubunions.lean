module
public import MCWDClassification.AnnularProjectedWholeLeaves
public import MCWDClassification.CompactCoordinateArcFamily

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Uniform compactness of projected leaf unions over compact subsets
of a fixed compact starting region. The coordinate-line formula makes the selected family of joining arcs
continuous through the compact injective restriction of the limit map. -/
theorem eventually_compact_translation_leaf_subunions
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
    ∀ᶠ n in atTop, ∀ S : Set unitDisc, IsCompact S → S ⊆ K →
      IsCompact (⋃ z : S, levelComponent (u n) ((p n).projection z)) := by
  have hφi : InjOn φ (ball (0 : ℂ) 1) := by
    intro z hz w hw heq
    exact (hl z hz).symm.trans ((congrArg ψ heq).trans (hl w hw))
  have hfree : ∀ᶠ n in atTop, ∀ z : unitDisc, (e n).val.val z ≠ z :=
    hne.mono (fun n hn z => discDeckGroup_fixed_point_free (p n) (e n) hn z)
  have hlevel : ∀ᶠ n in atTop, ∀ z : unitDisc,
      (φ (G n z : ℂ)).im = (φ (G n ((e n).val.val z) : ℂ)).im :=
    Eventually.of_forall (fun n z => imaginary_level_eq_of_translation_equivariance
      H φ htrans (G n) (e n).val (Ψ n (e n)) (hΨ n (e n)) z)
  have harcs := eventually_annular_coordinate_arcs_with_coordinate G hG hlim (fun n => (e n).val) he
    hfree Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright Complex.imCLM.toLinearMap
    hlevel K hK hr hrR hR hKr
  have hwhole := eventually_projected_deck_arcs_eq_levelComponent
    p G hG hlim H φ hφ hφi htrans Ψ hΨ e he u hu hR
  have hinj := annular_segments_in_limit_map_image G hG hlim (fun n => (e n).val) he
    Ω hΩ φ ψ hφ hψ hmφ hl K hK hr hrR hR hKr
  filter_upwards [harcs, hwhole, hinj] with n ha hw hn
  intro S hS hSK
  have hex (z : S) := ha z (hSK z.property)
  choose β hβ using hex
  let f : unitDisc → ℂ := fun z => φ (G n z : ℂ)
  have hf : Continuous f := hφ.comp_continuous
    (continuous_subtype_val.comp (hG n).continuous) (fun z => (G n z).property)
  have hfi : InjOn f {z : unitDisc | ‖(z : ℂ)‖ ≤ R} := by
    intro a ha b hb hab
    apply hn.1 ha hb
    exact Subtype.ext (hφi (G n a).property (G n b).property hab)
  have hecont : Continuous (fun z => f ((e n).val.val z)) :=
    hf.comp (e n).val.val.continuous
  have hc := isCompact_union_coordinate_arc_ranges f
    {z : unitDisc | ‖(z : ℂ)‖ ≤ R} S (isCompact_disc_norm_sublevel R hR) hS
    hf.continuousOn hfi (e n).val.val hf.continuousOn hecont.continuousOn β
    (by intro z t; obtain ⟨_, _, _, hb, _, _, _⟩ := hβ z; exact hb t)
    (by intro z t; obtain ⟨_, _, _, _, _, _, hc⟩ := hβ z; exact hc t)
  have heq (z : S) : (p n).projection '' range (β z) =
      levelComponent (u n) ((p n).projection z) := by
    obtain ⟨hi, h0, h1, hb, hlev, _, _⟩ := hβ z
    exact hw z (β z) hi h0 h1 hb hlev
  have hcimage := hc.image (p n).holomorphic.continuous
  simpa only [image_iUnion, heq] using hcimage

end MCWDClassification
