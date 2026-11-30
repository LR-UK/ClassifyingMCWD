module
public import MCWDClassification.InjectivityRadiusComparison
public import MCWDClassification.ThickRadiusLimits

@[expose] public section
open Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The radius-limit alternative in the thick case is common to all
starting points. This does not assert the disputed monotonicity clause
of Theorem 6.1. -/
theorem thick_radius_common_alternative (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthick : F.EssentiallyThick) :
    (∀ z : F.U 0, Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
    (∀ z : F.U 0, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r)) := by
  by_cases hex : ∃ z : F.U 0,
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)
  · obtain ⟨z, hz⟩ := hex
    left
    intro w
    rcases F.thick_radius_limit_alternative hF hthick w with hw | ⟨r, _, hr, hw⟩
    · exact hw
    · have hle : (⊤ : ℝ≥0∞) ≤ r + ENNReal.ofReal (F.orbitDistance 0 w z) :=
        le_of_tendsto_of_tendsto hz (hw.add tendsto_const_nhds)
          (Eventually.of_forall (fun n => F.orbit_radius_le_add_initial_distance w z n))
      have hfin : r + ENNReal.ofReal (F.orbitDistance 0 w z) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨hr, ENNReal.ofReal_lt_top⟩
      exact False.elim (not_lt_of_ge hle hfin)
  · right
    intro z
    rcases F.thick_radius_limit_alternative hF hthick z with hz | hz
    · exact False.elim (hex ⟨z, hz⟩)
    · exact hz

end MCWDClassification.HyperbolicSystem
