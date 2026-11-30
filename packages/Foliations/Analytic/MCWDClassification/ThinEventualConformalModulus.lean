module
public import MCWDClassification.LateTranslationModulus

@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/-- For the actual thin eventually-isometric system, the late surfaces are
either conformal punctured discs or conformal round annuli with diverging
round moduli. No limit group, period, or annulus coordinate is assumed. -/
theorem thin_eventually_isometric_conformal_modulus_alternatives
    (F : HyperbolicSystem) (hF : F.InfinitesimallyEventuallyIsometric)
    (hthin : F.EssentiallyThin) :
    (∃ N : ℕ, ∀ n, HasConformalRoundAnnulusModel (F.U (n + N)) 0) ∨
    (∃ (N : ℕ) (r : ℕ → ℝ),
      (∀ n, 0 < r n ∧ r n < 1 ∧ HasConformalRoundAnnulusModel (F.U (n + N)) (r n)) ∧
      Tendsto (fun n => roundAnnulusModulus (r n) 1) atTop atTop) := by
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
  have hid : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val :=
    ⟨N, fun n hn => (hN n hn).2⟩
  rcases hmodels hn with hhalf | ⟨height, hh, hstrip⟩
  · exact Or.inl (late_halfPlane_conformal_puncturedDiscs F z L H hhalf Ψ hid hr)
  · exact Or.inr (late_strip_annuli_moduli_tendsto_atTop F z L H height hh hstrip Ψ hid hr)
end MCWDClassification
