module
public import MCWDClassification.CompactAnalyticUniformValence
public import MCWDClassification.RamificationFiniteExhaustion
public import FunctionTheory.Analytic.CompactCriticalPoints

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace MCWDClassification

/-- Compact analytic source sets have finite total ramification when their
germs are nonconstant. This uses the existing finite-critical-points theorem
and the existing finite-support formula for total ramification. -/
theorem totalRamification_ne_top_on_compact
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K)
    (hnc : ∀ a ∈ K, ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    totalRamification f K ≠ ⊤ := by
  classical
  have hcrit := FunctionTheory.finite_critical_points_of_locally_nonconstant hK hf hnc
  have he := totalRamification_eq_sum_of_finite_support hcrit
    (fun z hz => hz.1) (by
      intro z hz hn
      apply (ramificationMultiplicity_eq_zero (hf z hz)).mpr
      intro hd
      exact hn ⟨hz,hd⟩)
  rw [he]
  apply ENat.sum_ne_top.mpr
  intro z hz
  have hzK := (hcrit.mem_toFinset.mp hz).1
  exact ramificationMultiplicity_ne_top_of_not_locally_constant (hf z hzK) (hnc z hzK)

/-- One finite bound controls the analytic weighted fibres of EVERY subset
of an actual compact analytic source. In particular it applies to an open
cut inside its compact closure. No valence or finite-layer premise occurs. -/
theorem exists_uniform_fibreMultiplicity_bound_on_compact
    (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K)
    (hnc : ∀ a ∈ K, ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ N : ℕ, ∀ S : Set ℂ, S ⊆ K → ∀ y : ℂ,
      fibreMultiplicity f S y ≤ (N : ℕ∞) := by
  obtain ⟨N,hN⟩ := exists_uniform_fibre_encard_bound_on_compact f hK hf hnc
  obtain ⟨R,hR⟩ := ENat.ne_top_iff_exists.mp (totalRamification_ne_top_on_compact hK hf hnc)
  refine ⟨N+R,fun S hSK y => ?_⟩
  have hcard : (S ∩ f ⁻¹' {y}).encard ≤ (N : ℕ∞) :=
    (encard_mono (inter_subset_inter_left _ hSK)).trans (hN y)
  rw [fibreMultiplicity_eq_encard_add_ramification (hf.mono hSK)
    (Set.finite_of_encard_le_coe hcard)]
  calc
    _ ≤ (N : ℕ∞) + totalRamification f K :=
      add_le_add hcard (totalRamification_mono (inter_subset_left.trans hSK))
    _ = ((N+R : ℕ) : ℕ∞) := by rw [← hR]; simp

end MCWDClassification
