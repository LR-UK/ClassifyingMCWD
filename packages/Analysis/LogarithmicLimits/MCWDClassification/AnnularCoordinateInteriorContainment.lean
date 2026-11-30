module
public import MCWDClassification.AnnularEndpointConvergence
public import MCWDClassification.CoordinateArcContainment

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification

/-- All actual coordinate joining segments eventually lie in the interior
of a common model region containing the limiting compact seed. This is
uniform over the seed and uses the paper's coalescing endpoint construction. -/
theorem eventually_annular_coordinate_segments_in_interior
    (G : ℕ → unitDisc → unitDisc) (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (Ω S : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ : unitDisc → ℂ) (hφ : Continuous φ) (hφΩ : ∀ a, φ a ∈ Ω)
    (K : Set unitDisc) (hK : IsCompact K) (hKS : MapsTo φ K (interior S)) :
    ∀ᶠ n in atTop, ∀ a ∈ K,
      segment ℝ (φ (G n a)) (φ (G n ((e n).val a))) ⊆ interior S := by
  obtain ⟨hA, hB⟩ := annular_endpoint_coordinates_tendstoUniformlyOn G hG e he φ hφ K hK
  have h := eventually_coordinate_segments_subset_on_compact K hK Ω hΩ
    (id : ℂ → ℂ) continuousOn_id
    (fun n a => φ (G n a)) (fun n a => φ (G n ((e n).val a))) φ
    hφ.continuousOn hA hB (fun n a _ => hφΩ (G n a))
    (fun n a _ => hφΩ (G n ((e n).val a))) (fun a _ => hφΩ a)
    (interior S) isOpen_interior hKS
  simpa only [image_id] using h

/-- Any joining arc contained in a smaller disc and with coordinate image
in the model interior lies in the open coordinate pullback. Projection then
places the entire represented leaf in the covering image of that neighbourhood. -/
theorem projected_arc_subset_coordinate_neighborhood
    {X T Y : Type*} (p : X → Y) (q : X → ℂ) (β : T → X)
    (V : Set X) (L : Set Y) (W : Set ℂ)
    (hβV : ∀ t, β t ∈ V) (hβW : ∀ t, q (β t) ∈ W)
    (hL : L = p '' range β) :
    L ⊆ p '' (V ∩ q ⁻¹' W) := by
  rw [hL]
  rintro y ⟨x, ⟨t, rfl⟩, rfl⟩
  exact ⟨β t, ⟨hβV t, hβW t⟩, rfl⟩

end MCWDClassification
