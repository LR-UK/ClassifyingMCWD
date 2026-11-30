module
public import MCWDClassification.CoordinateLeafPieces

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- The connecting arc in a translation leaf (Theorem 4.7, lines 912--914):
the inverse coordinate map carries the straight segment to an injective
continuous parametrisation with the prescribed endpoints and level. -/
theorem exists_coordinate_leaf_arc_with_coordinate
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (a b : ℂ)
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hφa : φ a ∈ Ω) (hφb : φ b ∈ Ω)
    (hab : a ≠ b) (heq : ℓ (φ a) = ℓ (φ b)) :
    ∃ α : C(Icc (0 : ℝ) 1, ℂ), Function.Injective α ∧
      α ⟨0, by simp⟩ = a ∧ α ⟨1, by simp⟩ = b ∧
      (∀ t, α t ∈ ball (0 : ℂ) 1) ∧
      (∀ t, ℓ (φ (α t)) = ℓ (φ a)) ∧
      range α = ψ '' segment ℝ (φ a) (φ b) ∧
      (∀ t, φ (α t) = AffineMap.lineMap (φ a) (φ b) (t : ℝ)) := by
  let s : Icc (0 : ℝ) 1 → ℂ := fun t => AffineMap.lineMap (φ a) (φ b) (t : ℝ)
  have hs : ∀ t, s t ∈ Ω := fun t => hΩ.lineMap_mem hφa hφb t.property
  have hsc : Continuous s := by dsimp [s]; fun_prop
  let α : C(Icc (0 : ℝ) 1, ℂ) := ⟨fun t => ψ (s t), hψ.comp_continuous hsc hs⟩
  have hneq : φ a ≠ φ b := fun h => hab ((hl a ha).symm.trans ((congrArg ψ h).trans (hl b hb)))
  refine ⟨α, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u htu
    apply Subtype.ext
    apply AffineMap.lineMap_injective ℝ hneq
    have h := congrArg φ htu
    change φ (ψ (s t)) = φ (ψ (s u)) at h
    simpa only [hr _ (hs t), hr _ (hs u)] using h
  · simpa [α, s] using hl a ha
  · simpa [α, s] using hl b hb
  · exact fun t => hmψ (hs t)
  · intro t
    change ℓ (φ (ψ (s t))) = _
    rw [hr _ (hs t)]
    simp only [s, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul, ← heq]
    ring
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨s t, (convex_segment (φ a) (φ b)).lineMap_mem
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) t.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [segment_eq_image_lineMap] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      exact ⟨⟨t, ht⟩, rfl⟩

  · intro t
    exact hr (s t) (hs t)

/-- The original interface, retaining the same chosen arc construction. -/
theorem exists_coordinate_leaf_arc
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (a b : ℂ)
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hφa : φ a ∈ Ω) (hφb : φ b ∈ Ω)
    (hab : a ≠ b) (heq : ℓ (φ a) = ℓ (φ b)) :
    ∃ α : C(Icc (0 : ℝ) 1, ℂ), Function.Injective α ∧
      α ⟨0, by simp⟩ = a ∧ α ⟨1, by simp⟩ = b ∧
      (∀ t, α t ∈ ball (0 : ℂ) 1) ∧
      (∀ t, ℓ (φ (α t)) = ℓ (φ a)) ∧
      range α = ψ '' segment ℝ (φ a) (φ b) := by
  obtain ⟨α, hi, h0, h1, hD, hlevel, hrange, _⟩ :=
    exists_coordinate_leaf_arc_with_coordinate Ω hΩ φ ψ hψ hmψ hl hr ℓ
      a b ha hb hφa hφb hab heq
  exact ⟨α, hi, h0, h1, hD, hlevel, hrange⟩

end MCWDClassification

