module
public import MCWDClassification.InfiniteCyclicDeckGroups
public import MCWDClassification.VanishingInjectivity

@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/-- The complete infinite-cyclic deck-group step at source line 796, with
all inputs from unfinished Lemma 4.3 explicit. No surface classification or
finite-degree conclusion is assumed. -/
theorem eventually_discDeckGroup_int_equiv
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (hfree : IsTorsionFreeSubgroup H.toSubgroup)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hΨ : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val)
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, Nonempty (Multiplicative ℤ ≃* discDeckGroup (L.cover n)) := by
  obtain ⟨N, hN⟩ := hΨ
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (F.eventually_not_simplyConnected_of_radius_tendsto_zero z hr)
  refine ⟨max N M, fun n hn => ?_⟩
  exact discDeckGroup_int_equiv_of_le_translation_group (L.cover n)
    (hM n (le_trans (le_max_right N M) hn)) H Ω hH hfree
    (subgroup_le_of_identity_hom (discDeckGroup (L.cover n)) H (Ψ n)
      (hN n (le_trans (le_max_left N M) hn)))

end MCWDClassification
