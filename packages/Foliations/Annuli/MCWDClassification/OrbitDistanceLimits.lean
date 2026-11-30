module
public import MCWDClassification.CompactOrbitDistanceConvergence
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The nonnegative decreasing orbit-distance sequence has this infimum
as its limit. This is the distance-limit function of the cited argument. -/
def orbitDistanceLimit (F : HyperbolicSystem) (x a : F.U 0) : ℝ :=
  ⨅ n : ℕ, F.orbitDistance n x a

theorem orbitDistance_tendsto_limit (F : HyperbolicSystem) (x a : F.U 0) :
    Tendsto (fun n => F.orbitDistance n x a) atTop (𝓝 (F.orbitDistanceLimit x a)) := by
  apply tendsto_atTop_ciInf
  · exact antitone_nat_of_succ_le (fun n => F.orbitDistance_succ_le n x a)
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact coverDistance_nonneg _ _ _

theorem orbitDistanceLimit_nonneg (F : HyperbolicSystem) (x a : F.U 0) :
    0 ≤ F.orbitDistanceLimit x a :=
  ge_of_tendsto (F.orbitDistance_tendsto_limit x a)
    (Eventually.of_forall (fun n => coverDistance_nonneg (F.discCover n) _ _))

/-- Compact uniform convergence holds without any contraction hypothesis. -/
theorem orbitDistance_tendstoUniformlyOn_limit (F : HyperbolicSystem) (a : F.U 0)
    (K : Set (F.U 0)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => F.orbitDistance n x a)
      (fun x => F.orbitDistanceLimit x a) atTop K :=
  F.orbitDistance_tendstoUniformlyOn_of_pointwise a _ K hK
    (fun x _ => F.orbitDistance_tendsto_limit x a)

/-- Continuity follows from the same equicontinuity and pointwise limits. -/
theorem continuous_orbitDistanceLimit (F : HyperbolicSystem) (a : F.U 0) :
    Continuous (fun x => F.orbitDistanceLimit x a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (tendsto_pi_nhds.mpr (fun y => F.orbitDistance_tendsto_limit y a)).continuousAt_of_equicontinuousAt
    (F.equicontinuous_orbitDistance a x)

/-- Vanishing of the distance limit is exactly convergence of that pair
of orbits to zero distance. -/
theorem orbitDistanceLimit_eq_zero_iff (F : HyperbolicSystem) (x a : F.U 0) :
    F.orbitDistanceLimit x a = 0 ↔
      Tendsto (fun n => F.orbitDistance n x a) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa only [h] using F.orbitDistance_tendsto_limit x a
  · intro h
    exact tendsto_nhds_unique (F.orbitDistance_tendsto_limit x a) h

/-- The global contraction predicate agrees with vanishing of all of
its actual orbit-distance limits. No lifting converse is assumed. -/
theorem globallyContracting_iff_distanceLimit_zero (F : HyperbolicSystem) :
    F.GloballyContracting ↔ ∀ x a, F.orbitDistanceLimit x a = 0 := by
  constructor
  · intro h x a
    exact (F.orbitDistanceLimit_eq_zero_iff x a).mpr (h x a)
  · intro h x a
    exact (F.orbitDistanceLimit_eq_zero_iff x a).mp (h x a)
end MCWDClassification.HyperbolicSystem


