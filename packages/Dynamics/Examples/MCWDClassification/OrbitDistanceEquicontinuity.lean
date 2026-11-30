module
public import MCWDClassification.Dynamics
public import MCWDClassification.CoverMetric
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The orbit maps are continuous in the original surface topologies. -/
theorem continuous_orbit (F : HyperbolicSystem) (n : ℕ) :
    Continuous (fun x => F.orbit x n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (F.holomorphic n).continuous.comp ih

/-- Reverse triangle inequality followed by Schwarz--Pick, as in the
compact-distance-convergence argument cited for Corollary 4.2. -/
theorem orbitDistance_abs_sub_le_initial (F : HyperbolicSystem)
    (n : ℕ) (a x y : F.U 0) :
    |F.orbitDistance n x a - F.orbitDistance n y a| ≤
      coverDistance (F.discCover 0) x y := by
  have h₁ := coverDistance_triangle (F.discCover n)
    (F.orbit x n) (F.orbit y n) (F.orbit a n)
  have h₂ := coverDistance_triangle (F.discCover n)
    (F.orbit y n) (F.orbit x n) (F.orbit a n)
  rw [coverDistance_comm (F.discCover n) (F.orbit y n) (F.orbit x n)] at h₂
  have h₃ := F.orbitDistance_le_initial n x y
  change coverDistance (F.discCover n) (F.orbit x n) (F.orbit y n) ≤
    coverDistance (F.discCover 0) x y at h₃
  unfold orbitDistance
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform equicontinuity with respect to the initial hyperbolic metric
implies equicontinuity in the given surface topology. -/
theorem equicontinuous_orbitDistance (F : HyperbolicSystem) (a : F.U 0) :
    Equicontinuous (fun n x => F.orbitDistance n x a) := by
  let : MetricSpace (F.U 0) := coverMetricSpace (F.discCover 0)
  let : PseudoMetricSpace (F.U 0) := (coverMetricSpace (F.discCover 0)).toPseudoMetricSpace
  let : EMetricSpace (F.U 0) := MetricSpace.toEMetricSpace
  let : PseudoEMetricSpace (F.U 0) := PseudoMetricSpace.toPseudoEMetricSpace
  let : WeakPseudoEMetricSpace (F.U 0) := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  have h : ∀ n, LipschitzWith 1 (fun x => F.orbitDistance n x a) := by
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |F.orbitDistance n x a - F.orbitDistance n y a| ≤ (1 : ℝ) * (coverMetricSpace (F.discCover 0)).dist x y
    simpa only [coverMetricSpace_dist, one_mul] using
      F.orbitDistance_abs_sub_le_initial n a x y
  exact (LipschitzWith.uniformEquicontinuous _ 1 h).equicontinuous

end MCWDClassification.HyperbolicSystem



