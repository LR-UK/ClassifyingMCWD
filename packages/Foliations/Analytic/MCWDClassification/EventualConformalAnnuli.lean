module
public import MCWDClassification.ConformalAnnulusModels
public import MCWDClassification.Sections.Section04Homomorphisms
public import MCWDClassification.EventualSurfaceModels

@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/-- The late covering groups give conformal annular coordinates when their
homomorphisms into the translation limit group become the identity. -/
theorem eventually_conformal_round_model_of_limit_group
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height))
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hΨ : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val)
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      HasConformalRoundAnnulusModel (F.U n) r := by
  obtain ⟨A, hA⟩ := hΨ
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (F.eventually_not_simplyConnected_of_radius_tendsto_zero z hr)
  refine ⟨max A B, fun n hn => ?_⟩
  exact conformal_round_model_of_translation_limit (L.cover n)
    (hB n (le_trans (le_max_right A B) hn)) H
    (subgroup_le_of_identity_hom (discDeckGroup (L.cover n)) H (Ψ n)
      (hA n (le_trans (le_max_left A B) hn))) hmodels

/-- The actual thin, infinitesimally eventually isometric system has
conformal round-annulus or punctured-disc coordinates at every sufficiently
late time. All limit-group hypotheses are supplied by Lemma 4.3. -/
theorem eventually_conformal_round_annuli
    (F : HyperbolicSystem) (hF : F.InfinitesimallyEventuallyIsometric)
    (hthin : F.EssentiallyThin) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      HasConformalRoundAnnulusModel (F.U n) r := by
  obtain ⟨z, s, hs, hz⟩ := hthin
  obtain ⟨L⟩ := nonempty_preferredDiscLift F z
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    obtain ⟨N, hN⟩ := hF
    have hsum : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hsum
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hzero, hmodels, hevent⟩ :=
    lemma_4_3 F z L hnc
  have hn : ¬ DiscreteTopology H := fun hd => (hthick.mp hd) ⟨z, s, hs, hz⟩
  have hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
    by_contra h
    exact hn (hzero.mpr h)
  obtain ⟨N, hN⟩ := hevent hF
  exact eventually_conformal_round_model_of_limit_group F z L H (hmodels hn) Ψ
    ⟨N, fun n hn => (hN n hn).2⟩ hr
end MCWDClassification
