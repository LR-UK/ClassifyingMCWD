module
public import MCWDClassification.DiscCoordinateCompactCriterion
public import MCWDClassification.TranslationModelData

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The local connected-leaf identity for the chosen translation model and
a bounded moving base point with fixed image under the limit maps. The
intersection is taken with a fixed Euclidean disc compactly inside the unit
disc, as required by the local uniform convergence argument. -/
theorem TranslationModelData.eventually_local_leaf_eq_coordinate_preimage
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (w : ℕ → unitDisc) (a : unitDisc)
    {s : ℝ} (hs : s < 1) (hw : ∀ᶠ n in atTop, ‖(w n : ℂ)‖ ≤ s)
    (ha : ∀ᶠ n in atTop, G n (w n) = a)
    {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, ∀ ℓ : ℂ →ₗ[ℝ] ℝ,
      {b : unitDisc | ‖(b : ℂ)‖ < r} ∩
        levelComponent (fun b : unitDisc => ℓ (D.coordinate (G n b))) (w n) =
      {b : unitDisc | ‖(b : ℂ)‖ < r} ∩
        {b : unitDisc | ℓ (D.coordinate (G n b)) = ℓ (D.coordinate a)} := by
  have hm : max r s < 1 := max_lt hr hs
  filter_upwards [disc_maps_eventually_leaf_iff_coordinate G hG hlim
    D.domain D.convex D.coordinate D.inverse D.analytic.continuousOn D.mapsTo
    D.inverse_analytic.continuousOn D.inverse_mapsTo D.left_inverse D.right_inverse hm,
    hw, ha] with n hn hwn han
  intro ℓ
  ext b
  constructor
  · rintro ⟨hb, hleaf⟩
    refine ⟨hb, ?_⟩
    have hv := levelComponent_subset (fun b : unitDisc => ℓ (D.coordinate (G n b))) (w n) hleaf
    simpa only [han] using hv
  · rintro ⟨hb, heq⟩
    refine ⟨hb, (hn ℓ (w n) b (hwn.trans (le_max_right _ _))
      (hb.le.trans (le_max_left _ _))).mpr ?_⟩
    simpa only [han] using heq.symm

end MCWDClassification
