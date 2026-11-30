module
public import MCWDClassification.GrandOrbitDiscreteDescent
public import MCWDClassification.GrandOrbitLimitRelation
public import MCWDClassification.LimitGroupGeometry

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The essentially thick conclusion of Proposition 4.8, with its discrete
limit group and nonconstant limit maps constructed from the system. -/
theorem grandOrbit_isDiscrete_of_essentiallyThick
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthick : F.EssentiallyThick)
    (w : F.U 0) : IsDiscrete (F.grandOrbit w) := by
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hr, hd, hz, he⟩ :=
    L.exists_limit_group_geometry hF
  let : DiscreteTopology H := hd.mpr hthick
  obtain ⟨a, rfl⟩ := (L.cover 0).surjective w
  apply (isDiscrete_projected_limit_orbit (L.cover 0) (G 0) (hG 0).1
    (hG 0).2.2.1 H (Ψ 0) (hΨ 0) (G 0 a)).mono
  intro w hw
  obtain ⟨b, rfl⟩ := (L.cover 0).surjective w
  obtain ⟨k, γ, hγ⟩ := L.grandOrbit_implies_limit_deck_relation G
    (fun k u => congrFun (hG k).2.2.2.2 u) H Ψ hΨ a b hw
  refine ⟨b, ⟨(Ψ k γ)⁻¹, ?_⟩, rfl⟩
  change (Ψ k γ).val.val.symm (G 0 a) = G 0 b
  rw [hγ, Homeomorph.symm_apply_apply]

end MCWDClassification.PreferredDiscLift
