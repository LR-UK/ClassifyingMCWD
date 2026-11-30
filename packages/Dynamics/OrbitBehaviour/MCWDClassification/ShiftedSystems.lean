module
public import MCWDClassification.InfinitesimalBasepoint
public import MCWDClassification.GeometryCompatibility
public import MCWDClassification.LiftDistortionTransport

@[expose] public section
open Set Function Filter
open scoped Topology Manifold BigOperators
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The same non-autonomous system viewed from time k. -/
def shift (F : HyperbolicSystem) (k : ℕ) : HyperbolicSystem where
  U := fun n => F.U (k + n)
  topology := fun n => F.topology (k + n)
  charts := fun n => F.charts (k + n)
  analytic := fun n => F.analytic (k + n)
  hausdorff := fun n => F.hausdorff (k + n)
  secondCountable := fun n => F.secondCountable (k + n)
  connected := fun n => F.connected (k + n)
  hyperbolic := fun n => F.hyperbolic (k + n)
  map := fun n => F.map (k + n)
  holomorphic := fun n => F.holomorphic (k + n)
  nonconstant := fun n => F.nonconstant (k + n)

@[simp] theorem shift_orbit (F : HyperbolicSystem) (k n : ℕ) (z : F.U 0) :
    (F.shift k).orbit (F.orbit z k) n = F.orbit z (k + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change F.map (k + n) ((F.shift k).orbit (F.orbit z k) n) =
      F.map (k + n) (F.orbit z (k + n))
    rw [ih]

/-- Changing the starting time does not change the intrinsic distortion
along the same orbit; the chosen uniformising covers may differ. -/
@[simp] theorem shift_distortion (F : HyperbolicSystem) (k n : ℕ) (z : F.U 0) :
    (F.shift k).distortion n (F.orbit z k) = F.distortion (k + n) z := by
  unfold distortion
  rw [shift_orbit]
  exact hyperbolicDistortion_cover_independent _ _ _ _ _ _

/-- Deleting finitely many terms preserves divergence of the defect series.
Proposition 3.3 then transfers contraction to every point of the later domain. -/
theorem shift_infinitesimallyContracting (F : HyperbolicSystem)
    (hF : F.InfinitesimallyContracting) (k : ℕ) :
    (F.shift k).InfinitesimallyContracting := by
  let z : F.U 0 := Classical.choice inferInstance
  apply ((F.shift k).infinitesimallyContracting_iff_at (F.orbit z k)).mpr
  simp only [shift_distortion]
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => F.distortion_defect_nonneg (k + n) z)]
  have hn := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => F.distortion_defect_nonneg n z)).mpr (hF z)
  intro hs
  apply hn
  apply (summable_nat_add_iff k).mp
  simpa only [Nat.add_comm] using hs

end MCWDClassification.HyperbolicSystem
