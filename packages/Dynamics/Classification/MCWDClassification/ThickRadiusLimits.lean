module
public import MCWDClassification.EssentialThinRadiusCriterion
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The positive finite-limit part of the thick radius alternative follows
from the checked Lemma 4.3 tail dichotomy. This deliberately makes no
monotonicity claim for the disputed wording of Theorem 6.1 (M61-01). -/
theorem thick_orbit_radius_limit_alternative
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hs : Summable (fun n => 1 - F.distortion n z))
    (hthick : F.EssentiallyThick) :
    Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤) ∨
      ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r) := by
  rcases P.orbit_radius_dichotomy hs with ht | ⟨N, hfin, hdec⟩
  · exact Or.inl ht
  · let r : ℝ≥0∞ := ⨅ n : ℕ, F.orbitInjectivityRadius (n + N) z
    have hanti : Antitone (fun n => F.orbitInjectivityRadius (n + N) z) := by
      intro m n hmn
      exact hdec (m + N) (by omega) (n + N) (by omega)
    have ht : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r) :=
      (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_iInf hanti)
    have hrfin : r < ⊤ := by
      have hle : r ≤ F.orbitInjectivityRadius (0 + N) z := iInf_le _ 0
      exact hle.trans_lt (hfin _ (by omega))
    have hrzero : r ≠ 0 := by
      intro he
      rw [he] at ht
      exact hthick ⟨z, id, strictMono_id, ht⟩
    exact Or.inr ⟨r, bot_lt_iff_ne_bot.mpr hrzero, hrfin, ht⟩

end MCWDClassification.PreferredDiscLift
namespace MCWDClassification.HyperbolicSystem

/-- At each base point of a thick infinitesimally noncontracting system,
the injectivity radius tends either to infinity or to a positive finite
limit. Uniformity of the alternative over base points is not asserted. -/
theorem thick_radius_limit_alternative (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthick : F.EssentiallyThick)
    (z : F.U 0) :
    Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤) ∨
      ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r) := by
  have hs : Summable (fun n => 1 - F.distortion n z) := by
    by_contra hn
    apply hF
    apply (F.infinitesimallyContracting_iff_at z).mpr
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mp hn
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  exact P.thick_orbit_radius_limit_alternative hs hthick

end MCWDClassification.HyperbolicSystem
