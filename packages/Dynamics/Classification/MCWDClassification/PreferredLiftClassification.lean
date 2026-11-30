module
public import MCWDClassification.PreferredLiftDistortion
public import MCWDClassification.InfinitesimalBasepoint

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift
open AreaDeficit.Surfaces
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- The preferred lift and original system have the same infinitesimal
 contracting type, by the displayed lift identity and Proposition 3.3. -/
theorem infinitesimallyContracting_iff :
    L.toSystem.InfinitesimallyContracting ↔ F.InfinitesimallyContracting := by
  rw [L.toSystem.infinitesimallyContracting_iff_at discZero,
    F.infinitesimallyContracting_iff_at z]
  simp_rw [L.distortion_zero]

/-- Summability and infinitely many strict terms agree for the two systems. -/
theorem infinitesimallySemiContracting_iff :
    L.toSystem.InfinitesimallySemiContracting ↔ F.InfinitesimallySemiContracting := by
  rw [L.toSystem.infinitesimallySemiContracting_iff_at discZero,
    F.infinitesimallySemiContracting_iff_at z]
  simp_rw [L.distortion_zero]

/-- The same eventual-isometry threshold works for the two systems. -/
theorem infinitesimallyEventuallyIsometric_iff :
    L.toSystem.InfinitesimallyEventuallyIsometric ↔ F.InfinitesimallyEventuallyIsometric := by
  rw [L.toSystem.infinitesimallyEventuallyIsometric_iff_at discZero,
    F.infinitesimallyEventuallyIsometric_iff_at z]
  simp_rw [L.distortion_zero]

end MCWDClassification.PreferredDiscLift
