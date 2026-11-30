module
public import MCWDClassification.DiscreteAffineCommutation
public import MCWDClassification.PreservedBoundaryPair

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A discrete disc-automorphism group with a common boundary fixed point is abelian. -/
theorem discrete_discGroup_commute_of_boundary_fixed_point
    (H : Subgroup DiscAut) [DiscreteTopology H] (a : Circle)
    (hfix : ∀ e : H, discAutClosedMap e.val ⟨a, by simp⟩ = (a : ℂ)) :
    ∀ e f : H, Commute e.val f.val := by
  apply discrete_positive_affine_group_commute translationHalfPlane
    (boundaryCayley a) (boundaryCayleyInv a)
    (analyticOnNhd_boundaryCayley a) (analyticOnNhd_boundaryCayleyInv a)
    (boundaryCayley_mapsTo a) (boundaryCayleyInv_mapsTo a)
    (fun _ hz => boundaryCayleyInv_boundaryCayley a hz)
    (fun _ hw => boundaryCayley_boundaryCayleyInv a hw)
    (fun t w hw => by simpa [translationHalfPlane] using hw) H
  intro e
  exact discAut_boundaryCayley_real_affine e.val a (hfix e)

/-- The singleton-boundary case for torsion-free Fuchsian groups. -/
theorem fuchsian_commute_of_boundary_fixed_point
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H) (a : Circle)
    (hfix : ∀ e : H, discAutClosedMap e.val ⟨a, by simp⟩ = (a : ℂ)) :
    ∀ e f : H, Commute e.val f.val := by
  let : DiscreteTopology H := hH.1
  exact discrete_discGroup_commute_of_boundary_fixed_point H.toSubgroup a hfix

end MCWDClassification
