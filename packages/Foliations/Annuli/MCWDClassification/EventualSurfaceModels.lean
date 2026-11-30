module
public import MCWDClassification.CyclicSurfaceModels
public import MCWDClassification.VanishingInjectivity

@[expose] public section
open Set Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/-- The eventual annular surface-model conclusion used in Corollary 4.4,
with the limit-group, identity-homomorphism and vanishing-radius outputs
of unfinished Lemma 4.3 kept as explicit intermediate inputs. -/
theorem eventually_surface_round_model
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height))
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hΨ : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val)
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      Nonempty (F.U n ≃ₜ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}) := by
  obtain ⟨A, hA⟩ := hΨ
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (F.eventually_not_simplyConnected_of_radius_tendsto_zero z hr)
  refine ⟨max A B, fun n hn => ?_⟩
  exact surface_round_model_of_translation_limit (L.cover n)
    (hB n (le_trans (le_max_right A B) hn)) H
    (subgroup_le_of_identity_hom (discDeckGroup (L.cover n)) H (Ψ n)
      (hA n (le_trans (le_max_left A B) hn))) hmodels

end MCWDClassification
