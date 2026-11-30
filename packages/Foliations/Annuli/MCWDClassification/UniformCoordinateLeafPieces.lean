module
public import MCWDClassification.CoordinateLeafPieces

@[expose] public section
open Set Metric
namespace MCWDClassification

/-- Coordinate segments with endpoints in a fixed compact subset of the disc
all pull back into one compact subset of the disc. This supplies uniform
compact control for the revised local-leaf argument, rather than a separate
compact joining set for each pair of endpoints. -/
theorem compact_uniform_coordinate_segments
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hψ : ContinuousOn ψ Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (A : Set ℂ) (hA : IsCompact A) (hAd : A ⊆ ball (0 : ℂ) 1) :
    ∃ B : Set ℂ, IsCompact B ∧ B ⊆ ball (0 : ℂ) 1 ∧
      ∀ a ∈ A, ∀ b ∈ A, ψ '' segment ℝ (φ a) (φ b) ⊆ B := by
  let P : Set (ℝ × ℂ × ℂ) := Icc (0 : ℝ) 1 ×ˢ ((φ '' A) ×ˢ (φ '' A))
  let q : ℝ × ℂ × ℂ → ℂ := fun p => (1 - p.1) • p.2.1 + p.1 • p.2.2
  have hP : IsCompact P := isCompact_Icc.prod
    ((hA.image_of_continuousOn (hφ.mono hAd)).prod
      (hA.image_of_continuousOn (hφ.mono hAd)))
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hqΩ : MapsTo q P Ω := by
    rintro ⟨t, a, b⟩ ⟨ht, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact hΩ (hmφ (hAd hx)) (hmφ (hAd hy))
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨ψ '' (q '' P), (hP.image hq).image_of_continuousOn
    (hψ.mono (by rintro z ⟨p, hp, rfl⟩; exact hqΩ hp)), ?_, ?_⟩
  · rintro z ⟨w, ⟨p, hp, rfl⟩, rfl⟩
    exact hmψ (hqΩ hp)
  · intro a ha b hb z hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
    have ht1 : t ≤ 1 := by linarith
    have hst' : 1 - t = s := by linarith
    refine ⟨s • φ a + t • φ b, ?_, rfl⟩
    refine ⟨(t, φ a, φ b), ⟨⟨ht, ht1⟩, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ?_⟩
    simp only [q, hst']

end MCWDClassification
