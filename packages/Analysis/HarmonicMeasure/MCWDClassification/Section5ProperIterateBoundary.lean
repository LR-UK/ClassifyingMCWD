module
public import MCWDClassification.Section5ProperLiftInner
public import MCWDClassification.PreferredLiftBridges
public import MCWDClassification.ProperSystemLeaves

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- Every finite lifted iterate of proper maps has unimodular radial norm
almost everywhere. This applies the paper's properness/end argument directly
to the finite proper iterate, without assuming inner-composition closure. -/
theorem PreferredDiscLift.ae_radial_norm_one_of_thin_proper_iterate
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (k m : ℕ) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r => ‖(liftedDiscIterate P.map k m
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)‖)
      radialApproach (𝓝 1) := by
  let : NoncompactSpace (F.U k) := F.noncompact_of_thin_noncontracting hF hthin k
  have hends := MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction
    (P.cover k) (F.hasGreenFunction_of_thin_noncontracting hF hthin k (F.orbit z k))
  filter_upwards [hends] with θ hθ
  obtain ⟨e, he, _⟩ := hθ
  apply proper_lift_disc_norm_one_of_compact_escape (F.iterate k m)
    (F.iterate_isProperMap hp k m) (P.cover (k + m)).projection
    (P.cover (k + m)).holomorphic.continuous
    (fun r => (P.cover k).projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))
    (fun r => liftedDiscIterate P.map k m (discRadiusPoint (circleMap 0 1 θ) (by simp) r))
  · intro r
    exact (P.iterate_projects k m _).symm
  · intro K hK
    filter_upwards [he K hK] with r hr
    exact e.region_subset_compl K hK hr

end MCWDClassification
