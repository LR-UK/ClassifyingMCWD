module
public import MCWDClassification.Systems
public import MCWDClassification.HyperbolicGeometry
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- Definition 2.5: hyperbolic distortions along the orbit. -/
def distortion (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) : ℝ :=
  hyperbolicDistortion (F.discCover n) (F.discCover (n + 1)) (F.map n) (F.orbit z n)

/-- The distance sequence for a non-autonomous system. -/
def orbitDistance (F : HyperbolicSystem) (n : ℕ) (z w : F.U 0) : ℝ :=
  coverDistance (F.discCover n) (F.orbit z n) (F.orbit w n)

/-- Definition 1.2(i), extended verbatim to systems as specified at line 339.
Divergence to positive infinity is expressed by finite partial sums. -/
def InfinitesimallyContracting (F : HyperbolicSystem) : Prop :=
  ∀ z : F.U 0, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - F.distortion n z))
    atTop atTop

/-- Definition 1.2(ii), in the non-autonomous setting. -/
def InfinitesimallySemiContracting (F : HyperbolicSystem) : Prop :=
  ∀ z : F.U 0, Summable (fun n => 1 - F.distortion n z) ∧
    Set.Infinite {n | F.distortion n z < 1}

/-- Definition 1.2(iii): a single time works for every initial point. -/
def InfinitesimallyEventuallyIsometric (F : HyperbolicSystem) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z : F.U 0, F.distortion n z = 1

theorem distortion_nonneg (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) :
    0 ≤ F.distortion n z :=
  hyperbolicDistortion_nonneg _ _ _ _

theorem distortion_le_one (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) :
    F.distortion n z ≤ 1 :=
  hyperbolicDistortion_le_one _ _ (F.holomorphic n) _

theorem distortion_defect_nonneg (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) :
    0 ≤ 1 - F.distortion n z := sub_nonneg.mpr (F.distortion_le_one n z)

/-- The iterated distance estimate used at line 587 of the paper. -/
theorem orbitDistance_succ_le (F : HyperbolicSystem) (n : ℕ) (z w : F.U 0) :
    F.orbitDistance (n + 1) z w ≤ F.orbitDistance n z w := by
  exact coverDistance_nonexpansive (F.discCover n) (F.discCover (n + 1))
    (F.holomorphic n) (F.orbit z n) (F.orbit w n)

theorem orbitDistance_le_initial (F : HyperbolicSystem) (n : ℕ) (z w : F.U 0) :
    F.orbitDistance n z w ≤ F.orbitDistance 0 z w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (F.orbitDistance_succ_le n z w).trans ih

end MCWDClassification.HyperbolicSystem
