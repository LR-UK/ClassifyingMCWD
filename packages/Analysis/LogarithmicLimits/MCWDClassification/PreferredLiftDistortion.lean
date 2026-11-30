module
public import MCWDClassification.PreferredLiftSystem
public import MCWDClassification.LiftDistortion
public import MCWDClassification.GeometryCompatibility

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The identity universal covering of the disc. -/
def identityDiscCover : DiscCover unitDisc where
  projection := id
  holomorphic := mdifferentiable_id
  covering := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply (show IsClosedMap (id : unitDisc → unitDisc) from IsClosedMap.id).isCoveringMapOn_of_isLocalHomeomorphOn
    · intro x hx
      simp
    · intro x hx
      exact ⟨(Homeomorph.refl unitDisc).toOpenPartialHomeomorph, Set.mem_univ x, rfl⟩
  surjective := Function.surjective_id

/-- With arbitrary chosen covers, a zero-fixing disc map has distortion at
 zero equal to its Euclidean derivative norm. -/
theorem disc_distortion_at_zero (p q : DiscCover unitDisc)
    (g : unitDisc → unitDisc) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hg0 : g discZero = discZero) :
    hyperbolicDistortion p q g discZero =
      ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ := by
  rw [hyperbolicDistortion_cover_independent p identityDiscCover q identityDiscCover]
  exact (pointed_lift_derivative_norm identityDiscCover identityDiscCover hg hg hg0 rfl).symm

/-- The displayed identity (2.6) for the actual lifted hyperbolic system. -/
theorem PreferredDiscLift.distortion_zero {F : HyperbolicSystem} {z : F.U 0}
    (L : PreferredDiscLift F z) (n : ℕ) :
    L.toSystem.distortion n discZero = F.distortion n z := by
  unfold HyperbolicSystem.distortion
  rw [L.toSystem_orbit_zero]
  change hyperbolicDistortion _ _ (L.map n) discZero = _
  exact (disc_distortion_at_zero (L.toSystem.discCover n) (L.toSystem.discCover (n + 1))
    (L.map n) (L.holomorphic n) (L.map_zero n)).trans (L.derivative_norm n)

end MCWDClassification
