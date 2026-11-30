module
public import MCWDClassification.ModelSurfaceAnnularLeafNeighborhoods
public import MCWDClassification.SurfaceAnnularRegularNeighborhoods

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Construct the model region from the compact seed and retain regular
nonzero coordinate derivative throughout the common whole-leaf neighbourhood. -/
theorem exists_model_surface_annular_regular_neighborhoods
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hmodel : Ω = translationHalfPlane ∨ ∃ h : ℝ, Ω = translationStrip h)
    (φ ψ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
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
    (hh : ∀ n x, RiemannDynamics.MHarmonicAt (u n) x)
    (K : Set unitDisc) (hK : IsCompact K) :
    ∃ W : ∀ n, Set (M n), ∀ᶠ n in atTop,
      IsOpen (W n) ∧
      (∀ a ∈ K, levelComponent (u n) ((p n).projection a) ⊆ W n) ∧
      (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W n)) ∧
      ∀ x ∈ W n,
        fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  by_cases hnon : K.Nonempty
  swap
  · refine ⟨fun _ => ∅, Eventually.of_forall (fun n => ?_)⟩
    exact ⟨isOpen_empty, fun a ha => (hnon ⟨a, ha⟩).elim,
      (fun t => by simp only [inter_empty]; exact isPreconnected_empty),
      fun x hx => hx.elim⟩
  have hc : Continuous (fun a : unitDisc => φ (a : ℂ)) :=
    hφ.continuousOn.comp_continuous continuous_subtype_val (fun a => a.property)
  obtain ⟨S, hS, hv, hs, hKS⟩ := exists_compact_region_for_translation_seed Ω hmodel
    (fun a : unitDisc => φ (a : ℂ)) hc (fun a => hmφ a.property) K hK hnon
  have hΩ : Convex ℝ Ω := by
    rcases hmodel with rfl | ⟨h, rfl⟩
    · exact convex_halfSpace_im_gt 0
    · exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  exact exists_surface_annular_regular_neighborhoods p G hG hlim H Ω S hΩ
    hS hv hs φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu hh K hK hKS

end MCWDClassification
