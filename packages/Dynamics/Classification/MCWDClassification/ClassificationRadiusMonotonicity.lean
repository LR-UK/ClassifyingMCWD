module
public import MCWDClassification.ThickRadiusBasepointAlternative

@[expose] public section
open Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The finite-limit branch of Lemma 4.3 retains its eventual decrease.
This uses the paper's radius dichotomy, without a new comparison argument. -/
theorem radius_eventually_nonincreasing_of_finite_limit (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (z : F.U 0) {r : ℝ≥0∞}
    (hr : r < ⊤)
    (ht : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
      F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z := by
  have hs : Summable (fun n => 1 - F.distortion n z) := by
    by_contra hn
    apply hF
    apply (F.infinitesimallyContracting_iff_at z).mpr
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mp hn
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  rcases P.orbit_radius_dichotomy hs with hinf | ⟨N, _, hdec⟩
  · have he : r = ⊤ := tendsto_nhds_unique ht hinf
    exact False.elim (ne_of_lt hr he)
  · exact ⟨N, hdec⟩

/-- Revised manuscript lines 1482–1484: the common thick alternative,
including the author's now explicit non-increasing direction. The threshold
and finite limit may depend on the starting point. -/
theorem thick_radius_common_monotone_alternative (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthick : F.EssentiallyThick) :
    (∀ z : F.U 0, Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
    (∀ z : F.U 0, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r) ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
        F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) := by
  rcases F.thick_radius_common_alternative hF hthick with hinf | hfin
  · exact Or.inl hinf
  · right
    intro z
    obtain ⟨r, hpos, hr, ht⟩ := hfin z
    exact ⟨r, hpos, hr, ht, F.radius_eventually_nonincreasing_of_finite_limit hF z hr ht⟩

/-- Revised manuscript lines 1485–1487: the thin radius conclusion includes
an eventually non-increasing tail, as well as convergence to zero. -/
theorem thin_radius_zero_and_eventually_nonincreasing (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∀ z : F.U 0,
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
        F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z := by
  intro z
  have ht := F.radius_tendsto_zero_of_thin_noncontracting hthin hF z
  exact ⟨ht, F.radius_eventually_nonincreasing_of_finite_limit hF z (by simp) ht⟩

end MCWDClassification.HyperbolicSystem
