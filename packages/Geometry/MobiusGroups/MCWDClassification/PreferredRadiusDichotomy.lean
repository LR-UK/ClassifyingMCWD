module
public import MCWDClassification.OrbitBehaviour
public import MCWDClassification.EventualRadiusDecrease
public import MCWDClassification.RadiusSequenceDichotomy
public import MCWDClassification.InjectivityCoverIndependence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The radius alternative of Lemma 4.3, without yet identifying the
limit group in the infinite-radius case. -/
theorem orbit_radius_dichotomy
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) :
    Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤) ∨
      ∃ N : ℕ, (∀ n ≥ N, F.orbitInjectivityRadius n z < ⊤) ∧
        ∀ m ≥ N, ∀ n ≥ m, F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z := by
  have he (n : ℕ) : injectivityRadius (L.cover n) ((L.cover n).projection discZero) =
      F.orbitInjectivityRadius n z := by
    rw [L.cover_zero]
    exact injectivityRadius_independent (L.cover n) (F.discCover n) _
  apply radius_sequence_dichotomy
  intro b
  have h := L.eventually_radius_decreases_below_bound hs (2 * (b : ℝ)) (by positivity)
  have hhalf : 2 * (b : ℝ) / 2 = b := by ring
  simpa only [he, hhalf, ENNReal.ofReal_natCast] using h

end MCWDClassification.PreferredDiscLift
