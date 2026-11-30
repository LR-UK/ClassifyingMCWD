module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Set Metric
namespace MCWDClassification

/-- A segment in a convex translation-coordinate domain pulls back to a
compact connected piece of a coordinate level. Taking the real or imaginary
linear functional gives the two leaf families used in Section 4. -/
theorem compact_coordinate_leaf_piece
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (a b : ℂ)
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hφa : φ a ∈ Ω) (hφb : φ b ∈ Ω)
    (heq : ℓ (φ a) = ℓ (φ b)) :
    ∃ C : Set ℂ, IsCompact C ∧ IsPreconnected C ∧
      C ⊆ ball (0 : ℂ) 1 ∧ a ∈ C ∧ b ∈ C ∧
      ∀ z ∈ C, ℓ (φ z) = ℓ (φ a) := by
  let S := segment ℝ (φ a) (φ b)
  have hS : S ⊆ Ω := hΩ.segment_subset hφa hφb
  have hcompact : IsCompact S := by
    dsimp [S]
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  refine ⟨ψ '' S, hcompact.image_of_continuousOn (hψ.mono hS),
    (convex_segment (φ a) (φ b)).isPreconnected.image ψ (hψ.mono hS), ?_, ?_, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact hmψ (hS hw)
  · exact ⟨φ a, left_mem_segment ℝ (φ a) (φ b), hl a ha⟩
  · exact ⟨φ b, right_mem_segment ℝ (φ a) (φ b), hl b hb⟩
  · rintro z ⟨w, hw, rfl⟩
    rw [hr w (hS hw)]
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
    simp only [map_add, map_smul, smul_eq_mul, ← heq]
    rw [← add_mul, hst, one_mul]

end MCWDClassification

