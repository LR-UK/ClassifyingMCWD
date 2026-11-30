module
public import MCWDClassification.AnnularTopology
public import MCWDClassification.EventualSurfaceModels
public import MCWDClassification.EventualCyclicDeckGroups
public import MCWDClassification.FiniteCoveringDegree
public import MCWDClassification.PreferredLiftBridges

@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/-- The two steps of the manuscript proof of Corollary 4.4, lines 796–798,
assembled from explicit limit-group outputs of unfinished Lemma 4.3.
This conditional reduction is not a public solution of Corollary 4.4. -/
theorem corollary_4_4_of_limit_group
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric)
    (H : ClosedSubgroup DiscAut)
    (hfree : IsTorsionFreeSubgroup H.toSubgroup)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height))
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hΨ : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val)
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, IsDoublyConnected (F.U n) ∧
      IsCoveringMap (F.map n) ∧ Surjective (F.map n) ∧
      ∀ y : F.U (n + 1), Finite {x : F.U n // F.map n x = y} := by
  obtain ⟨A, hA⟩ := eventually_surface_round_model F z L H hmodels Ψ hΨ hr
  have hZ : ∃ N : ℕ, ∀ n ≥ N,
      Nonempty (Multiplicative ℤ ≃* discDeckGroup (L.cover n)) := by
    rcases hmodels with hh | ⟨height, _, hh⟩
    · exact eventually_discDeckGroup_int_equiv F z L H translationHalfPlane hh hfree Ψ hΨ hr
    · exact eventually_discDeckGroup_int_equiv F z L H (translationStrip height) hh hfree Ψ hΨ hr
  obtain ⟨Φ, hΦ⟩ := L.exists_deck_homs
  obtain ⟨B, hB⟩ := eventually_finite_covering_of_integer_deck_groups F z L hF Φ hΦ hZ
  refine ⟨max A B, fun n hn => ?_⟩
  exact ⟨hA n (le_trans (le_max_left A B) hn),
    hB n (le_trans (le_max_right A B) hn)⟩

end MCWDClassification
