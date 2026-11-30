module
public import MCWDClassification.ThinThirdMode
public import MCWDClassification.ThinIsometricPairs
public import MCWDClassification.EssentialThinRadiusCriterion

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The trimodal and radius conclusions of the author-adjusted Theorem 6.1:
every nonexceptional pair exhibits one of the three distance behaviours,
each behaviour occurs, and all orbit injectivity radii tend to zero.
No connectivity claim is included. -/
theorem thin_eventuallyIsometric_three_modes (F : HyperbolicSystem)
    (hthin : F.EssentiallyThin) (hF : F.InfinitesimallyEventuallyIsometric) :
    (∀ x y : F.U 0, ¬ F.EventuallyCoincident x y →
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ∨
      (∃ c : ℝ, 0 < c ∧
        Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n x y) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c)) ∧
    (∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)) ∧
    (∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n x y) ∧
    (∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ∧
    (∀ z : F.U 0, Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) := by
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := Classical.choice inferInstance
    obtain ⟨N, hN⟩ := hF
    have hs : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs
  refine ⟨?_, F.exists_contracting_pair_of_thin_noncontracting hthin hnc,
    F.exists_nonconstant_positive_limit_pair_of_thin_eventuallyIsometric hthin hF,
    F.exists_eventually_isometric_pair_of_thin hthin hF,
    F.radius_tendsto_zero_of_thin_noncontracting hthin hnc⟩
  intro x y hne
  by_cases hzero : Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)
  · exact Or.inl hzero
  · apply Or.inr
    by_cases he : ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c
    · exact Or.inr ((F.eventually_constant_distance_iff_positive_constant x y
        (fun n h => hne ⟨n, h⟩)).mp he)
    · exact Or.inl ⟨F.orbitDistanceLimit x y,
        (F.orbitDistanceLimit_pos_iff_not_contracting x y).mpr hzero,
        F.orbitDistance_tendsto_limit x y,
        (F.not_eventually_constant_distance_iff_limit_lt x y).mp he⟩

end MCWDClassification.HyperbolicSystem
