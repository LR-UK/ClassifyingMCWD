module
public import MCWDClassification.SurfaceAnnularLeafNeighborhoods
public import MCWDClassification.CompactTranslationRegions

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Construct the simultaneous compact coordinate region in either of the
translation models, from the compact disc seed and its continuous coordinate. -/
theorem exists_compact_region_for_translation_seed
    (Ω : Set ℂ) (hmodel : Ω = translationHalfPlane ∨ ∃ h : ℝ, Ω = translationStrip h)
    (φ : unitDisc → ℂ) (hφ : Continuous φ) (hφΩ : ∀ a, φ a ∈ Ω)
    (K : Set unitDisc) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ S : Set ℂ, IsCompact S ∧ Convex ℝ S ∧ S ⊆ Ω ∧ MapsTo φ K (interior S) := by
  have hc : IsCompact (φ '' K) := hK.image hφ
  have hn : (φ '' K).Nonempty := hne.image φ
  have hm : φ '' K ⊆ Ω := by
    rintro w ⟨a, _, rfl⟩
    exact hφΩ a
  rcases hmodel with rfl | ⟨h, rfl⟩
  · obtain ⟨S, hS, hv, hi, hs⟩ := exists_compact_convex_region_in_halfPlane (φ '' K) hc hn hm
    exact ⟨S, hS, hv, hs, fun a ha => hi (mem_image_of_mem φ ha)⟩
  · obtain ⟨S, hS, hv, hi, hs⟩ := exists_compact_convex_region_in_strip (φ '' K) hc hn
      (fun w hw => hm hw)
    exact ⟨S, hS, hv, hs, fun a ha => hi (mem_image_of_mem φ ha)⟩

/-- In either translation model, the common surface neighbourhoods are
constructed for every compact seed without assuming a model region. -/
theorem exists_model_surface_annular_leaf_neighborhoods
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hmodel : Ω = translationHalfPlane ∨ ∃ h : ℝ, Ω = translationStrip h)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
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
    (K : Set unitDisc) (hK : IsCompact K) :
    ∃ W : ∀ n, Set (M n), ∀ᶠ n in atTop,
      IsOpen (W n) ∧
      (∀ a ∈ K, levelComponent (u n) ((p n).projection a) ⊆ W n) ∧
      ∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W n) := by
  by_cases hnon : K.Nonempty
  swap
  · refine ⟨fun _ => ∅, Eventually.of_forall (fun n => ?_)⟩
    exact ⟨isOpen_empty, fun a ha => (hnon ⟨a, ha⟩).elim,
      fun t => by simp only [inter_empty]; exact isPreconnected_empty⟩
  have hc : Continuous (fun a : unitDisc => φ (a : ℂ)) :=
    hφ.comp_continuous continuous_subtype_val (fun a => a.property)
  obtain ⟨S, hS, hv, hs, hKS⟩ := exists_compact_region_for_translation_seed Ω hmodel
    (fun a : unitDisc => φ (a : ℂ)) hc (fun a => hmφ a.property) K hK hnon
  have hΩ : Convex ℝ Ω := by
    rcases hmodel with rfl | ⟨h, rfl⟩
    · exact convex_halfSpace_im_gt 0
    · exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  exact exists_surface_annular_leaf_neighborhoods p G hG hlim H Ω S hΩ
    hS hv hs φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu K hK hKS

end MCWDClassification
