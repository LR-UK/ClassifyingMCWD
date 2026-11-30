module
public import MCWDClassification.OrbitDistanceAttainment
public import MCWDClassification.CoverDistanceSeparation

@[expose] public section
open Filter AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification.HyperbolicSystem

/-- The positive-limit alternative in original TEX 883--887. -/
theorem orbitDistanceLimit_pos_iff_not_contracting (F : HyperbolicSystem) (x y : F.U 0) :
    0 < F.orbitDistanceLimit x y ↔
      ¬ Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) := by
  rw [← F.orbitDistanceLimit_eq_zero_iff x y]
  exact (lt_iff_le_and_ne).trans (by
    simp only [F.orbitDistanceLimit_nonneg x y, true_and, ne_eq, eq_comm])

/-- For noncoalescing orbits an eventual constant distance is positive. -/
theorem eventually_constant_distance_iff_positive_constant
    (F : HyperbolicSystem) (x y : F.U 0)
    (hne : ∀ n, F.orbit x n ≠ F.orbit y n) :
    (∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn⟩ := hc.exists
    refine ⟨c, ?_, hc⟩
    rw [← hn]
    exact coverDistance_pos_of_ne (F.discCover n) (hne n)
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩

/-- Nonconstant convergence means no finite orbit distance attains the
limit; this does not assert strict decrease at every step. -/
theorem not_eventually_constant_distance_iff_limit_lt
    (F : HyperbolicSystem) (x y : F.U 0) :
    (¬ ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
      ∀ n, F.orbitDistanceLimit x y < F.orbitDistance n x y := by
  rw [F.eventually_constant_distance_iff_eq_limit,
    F.eventually_distance_eq_limit_iff_attained, not_exists]
  constructor
  · intro h n
    exact lt_of_le_of_ne (F.orbitDistanceLimit_le x y n) (Ne.symm (h n))
  · intro h n
    exact ne_of_gt (h n)

end MCWDClassification.HyperbolicSystem
