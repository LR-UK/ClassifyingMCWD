module
public import MCWDClassification.DiscDistortionChainRule
public import MCWDClassification.GrandOrbits
public import MCWDClassification.GeometryCompatibility
public import MCWDClassification.ProductDefectContraction

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold BigOperators
noncomputable section
namespace MCWDClassification
namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- The disc chain-rule factor is exactly the intrinsic surface distortion. -/
theorem map_discDistortion_eq (L : PreferredDiscLift F z) (n : ℕ) (x : unitDisc) :
    discMapDistortion (L.map n) x =
      hyperbolicDistortion (F.discCover n) (F.discCover (n + 1)) (F.map n)
        ((L.cover n).projection x) := by
  have h := hyperbolicDistortion_lift_formula (L.cover n) (L.cover (n + 1))
    (F.holomorphic n) (L.holomorphic n) (L.intertwines n) x
  exact h.symm.trans (hyperbolicDistortion_cover_independent
    (L.cover n) (F.discCover n) (L.cover (n + 1)) (F.discCover (n + 1)) _ _)

/-- Along a lifted orbit, the chain-rule factors are the manuscript's lambda_n. -/
theorem orbit_discDistortion_eq (L : PreferredDiscLift F z) (n : ℕ) (x : unitDisc) :
    discMapDistortion (L.map n) (liftedDiscIterate L.map 0 n x) =
      F.distortion n ((L.cover 0).projection x) := by
  rw [L.map_discDistortion_eq, L.lifted_orbit_projects]
  rfl

/-- Infinitesimal contraction makes the hyperbolic distortions of the lifted
iterates tend to zero at each initial point, by the chain rule and the
divergent-defect product estimate. -/
theorem iterate_discDistortion_tendsto_zero_of_contracting
    (L : PreferredDiscLift F z) (hF : F.InfinitesimallyContracting) (x : unitDisc) :
    Tendsto (fun n => discMapDistortion (liftedDiscIterate L.map 0 n) x)
      atTop (𝓝 0) := by
  have hp := prod_tendsto_zero_of_defect_sums_tendsto_top
    (fun n => F.distortion n ((L.cover 0).projection x))
    (fun n => F.distortion_nonneg n _) (hF ((L.cover 0).projection x))
  simpa only [L.iterate_discMapDistortion, Nat.zero_add, L.orbit_discDistortion_eq] using hp

end PreferredDiscLift
end MCWDClassification
