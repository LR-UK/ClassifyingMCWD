module
public import MCWDClassification.CompactArcPullback
public import MCWDClassification.AnnularLimitMapImage

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Assemble the connecting coordinate arc and its inverse under the
compact injective restriction of a disc limit map (Theorem 4.7, lines
912--915). The resulting arc stays in one pulled-back coordinate leaf. -/
theorem exists_disc_coordinate_pullback_arc_with_coordinate
    (G : unitDisc → unitDisc) (K : Set unitDisc) (hK : IsCompact K)
    (hG : ContinuousOn G K) (hi : InjOn G K)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (x y : unitDisc)
    (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (heq : ℓ (φ (G x : ℂ)) = ℓ (φ (G y : ℂ)))
    (hseg : ψ '' segment ℝ (φ (G x : ℂ)) (φ (G y : ℂ)) ⊆
      (fun a : unitDisc => (G a : ℂ)) '' K) :
    ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
      β ⟨0, by simp⟩ = x ∧ β ⟨1, by simp⟩ = y ∧
      (∀ t, β t ∈ K) ∧
      (∀ t, ℓ (φ (G (β t) : ℂ)) = ℓ (φ (G x : ℂ))) ∧
      y ∈ levelComponent (fun a => ℓ (φ (G a : ℂ))) x ∧
      (∀ t, φ (G (β t) : ℂ) =
        AffineMap.lineMap (φ (G x : ℂ)) (φ (G y : ℂ)) (t : ℝ)) := by
  have hne : (G x : ℂ) ≠ (G y : ℂ) :=
    fun h => hxy (hi hx hy (Subtype.ext h))
  obtain ⟨α, hα, hα0, hα1, hαD, hαlevel, hαrange, hαcoord⟩ :=
    exists_coordinate_leaf_arc_with_coordinate Ω hΩ φ ψ hψ hmψ hl hr ℓ
      (G x : ℂ) (G y : ℂ) (G x).property (G y).property
      (hmφ (G x).property) (hmφ (G y).property) hne heq
  have hcont : ContinuousOn (fun a : unitDisc => (G a : ℂ)) K :=
    continuous_subtype_val.comp_continuousOn hG
  have hinj : InjOn (fun a : unitDisc => (G a : ℂ)) K :=
    fun a ha b hb hab => hi ha hb (Subtype.ext hab)
  obtain ⟨β, hβ, hβ0, hβ1, hβK, hβG⟩ :=
    exists_injective_arc_compact_pullback (fun a : unitDisc => (G a : ℂ)) K hK
      hcont hinj α hα (hαrange ▸ hseg) x y hx hy hα0 hα1
  have hlevel (t) : ℓ (φ (G (β t) : ℂ)) = ℓ (φ (G x : ℂ)) := by
    rw [hβG t]
    exact hαlevel t
  refine ⟨β, hβ, hβ0, hβ1, hβK, hlevel, ?_, ?_⟩
  · apply (isPreconnected_range β.continuous).subset_connectedComponentIn
      (show x ∈ range β from ⟨⟨0, by simp⟩, hβ0⟩) ?_
      (show y ∈ range β from ⟨⟨1, by simp⟩, hβ1⟩)
    rintro a ⟨t, rfl⟩
    exact hlevel t
  · intro t
    rw [hβG t]
    exact hαcoord t

/-- Compatibility interface for the same coordinate-line pullback arc. -/
theorem exists_disc_coordinate_pullback_arc
    (G : unitDisc → unitDisc) (K : Set unitDisc) (hK : IsCompact K)
    (hG : ContinuousOn G K) (hi : InjOn G K)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (x y : unitDisc)
    (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (heq : ℓ (φ (G x : ℂ)) = ℓ (φ (G y : ℂ)))
    (hseg : ψ '' segment ℝ (φ (G x : ℂ)) (φ (G y : ℂ)) ⊆
      (fun a : unitDisc => (G a : ℂ)) '' K) :
    ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
      β ⟨0, by simp⟩ = x ∧ β ⟨1, by simp⟩ = y ∧
      (∀ t, β t ∈ K) ∧
      (∀ t, ℓ (φ (G (β t) : ℂ)) = ℓ (φ (G x : ℂ))) ∧
      y ∈ levelComponent (fun a => ℓ (φ (G a : ℂ))) x := by
  obtain ⟨β, hiβ, h0, h1, hKβ, hlevel, hcomponent, _⟩ :=
    exists_disc_coordinate_pullback_arc_with_coordinate G K hK hG hi Ω hΩ φ ψ
      hψ hmψ hmφ hl hr ℓ x y hx hy hxy heq hseg
  exact ⟨β, hiβ, h0, h1, hKβ, hlevel, hcomponent⟩

end MCWDClassification
