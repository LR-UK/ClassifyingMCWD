module
public import MCWDClassification.TranslationModelLocalLeaves
public import MCWDClassification.GrandOrbitLimitRelation
public import MCWDClassification.PreferredLimitUniqueness

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The local connected-leaf identity along an actual preferred lifted orbit.
Schwarz's lemma supplies the compact bound and the limit-map recurrence
supplies the fixed image. No orbit-bound or fixed-image hypothesis is added. -/
theorem PreferredDiscLift.eventually_local_coordinate_leaf_identity
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (hrec : ∀ n a, G n a = G (n + 1) (P.map n a))
    (w : unitDisc) {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, ∀ ℓ : ℂ →ₗ[ℝ] ℝ,
      {b : unitDisc | ‖(b : ℂ)‖ < r} ∩
        levelComponent (fun b : unitDisc => ℓ (D.coordinate (G n b)))
          (liftedDiscIterate P.map 0 n w) =
      {b : unitDisc | ‖(b : ℂ)‖ < r} ∩
        {b : unitDisc | ℓ (D.coordinate (G n b)) = ℓ (D.coordinate (G 0 w))} := by
  apply D.eventually_local_leaf_eq_coordinate_preimage G hG hlim
    (fun n => liftedDiscIterate P.map 0 n w) (G 0 w)
    (mem_ball_zero_iff.mp w.property) _ _ hr
  · exact Filter.Eventually.of_forall (fun n => pointed_discMap_norm_le _
      (P.pointed_lifted_iterate 0 n).1 (P.pointed_lifted_iterate 0 n).2 w)
  · exact Filter.Eventually.of_forall (fun n => by
      simpa only [Nat.zero_add] using (P.limit_factor_through_iterate G hrec 0 n w).symm)

end MCWDClassification
