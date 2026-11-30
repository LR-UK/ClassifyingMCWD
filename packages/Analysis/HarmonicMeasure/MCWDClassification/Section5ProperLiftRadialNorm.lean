module
public import MCWDClassification.CoverRadialGreenEnds
public import MCWDClassification.PreferredLiftData
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A disc path escaping every compact subset has norm tending to one.
This needs no pre-existing complex radial limit. -/
theorem tendsto_disc_norm_one_of_compact_escape
    {A : Type*} {l : Filter A} (γ : A → unitDisc)
    (hesc : ∀ K : Set unitDisc, IsCompact K → ∀ᶠ a in l, γ a ∉ K) :
    Tendsto (fun a => ‖(γ a : ℂ)‖) l (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let R : ℝ := max a 0
    have hR : 0 ≤ R := le_max_right _ _
    have hR1 : R < 1 := max_lt ha zero_lt_one
    let K : Set unitDisc := {z | ‖(z : ℂ)‖ ≤ R}
    have hKimage : (Subtype.val : unitDisc → ℂ) '' K = closedBall (0 : ℂ) R := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_closedBall_zero_iff.mpr hw
      · intro hz
        have hzR := mem_closedBall_zero_iff.mp hz
        exact ⟨⟨z, mem_ball_zero_iff.mpr (hzR.trans_lt hR1)⟩, hzR, rfl⟩
    have hK : IsCompact K := IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hKimage.symm ▸ isCompact_closedBall (0 : ℂ) R)
    filter_upwards [hesc K hK] with t ht
    have hlarge : R < ‖(γ t : ℂ)‖ := lt_of_not_ge ht
    exact (le_max_left a 0).trans_lt hlarge
  · intro b hb
    exact Filter.Eventually.of_forall (fun t =>
      (mem_ball_zero_iff.mp (γ t).property).trans hb)

/-- Properness carries compact escape through an intertwining lift. This
is the geometric argument in the first paragraph of the proof of5.5. -/
theorem proper_lift_disc_norm_one_of_compact_escape
    {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {l : Filter A}
    (f : X → Y) (hf : IsProperMap f) (π : unitDisc → Y) (hπ : Continuous π)
    (γ : A → X) (η : A → unitDisc) (hcomm : ∀ a, f (γ a) = π (η a))
    (hesc : ∀ K : Set X, IsCompact K → ∀ᶠ a in l, γ a ∉ K) :
    Tendsto (fun a => ‖(η a : ℂ)‖) l (𝓝 1) := by
  apply tendsto_disc_norm_one_of_compact_escape η
  intro K hK
  have hL : IsCompact (f ⁻¹' (π '' K)) := hf.isCompact_preimage (hK.image hπ)
  filter_upwards [hesc _ hL] with a ha
  intro hη
  apply ha
  exact ⟨η a, hη, (hcomm a).symm⟩

/-- A proper system map forces its preferred disc lift to approach the
unit circle along every direction where the source covering approaches an
end. The almost-everywhere end theorem is a separate analytic input. -/
theorem PreferredDiscLift.radial_norm_one_of_proper_map_and_end
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (hp : IsProperMap (F.map n)) (ζ : Circle)
    (e : SurfaceEnd (F.U n))
    (he : SurfaceEnd.TendsToEndAlong
      (fun r => (P.cover n).projection (discRadiusPoint (ζ : ℂ) (by simp) r))
      radialApproach e) :
    Tendsto (fun r => ‖(P.map n (discRadiusPoint (ζ : ℂ) (by simp) r) : ℂ)‖)
      radialApproach (𝓝 1) := by
  apply proper_lift_disc_norm_one_of_compact_escape (F.map n) hp
    (P.cover (n + 1)).projection (P.cover (n + 1)).holomorphic.continuous
    (fun r => (P.cover n).projection (discRadiusPoint (ζ : ℂ) (by simp) r))
    (fun r => P.map n (discRadiusPoint (ζ : ℂ) (by simp) r))
  · intro r
    exact congrFun (P.intertwines n) _
  · intro K hK
    filter_upwards [he K hK] with r hr
    exact e.region_subset_compl K hK hr

/-- The geometric inner-function step of5.5, conditional only on the
almost-everywhere end-convergence assertion required from5.4. It does not
assume the boundary norm conclusion or a complex Fatou limit. -/
theorem PreferredDiscLift.ae_radial_norm_one_of_proper_map_and_ends
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (hp : IsProperMap (F.map n))
    [MeasurableSpace Circle] (μ : Measure Circle)
    (hends : ∀ᵐ ζ : Circle ∂μ, ∃ e : SurfaceEnd (F.U n),
      SurfaceEnd.TendsToEndAlong
        (fun r => (P.cover n).projection (discRadiusPoint (ζ : ℂ) (by simp) r))
        radialApproach e) :
    ∀ᵐ ζ : Circle ∂μ,
      Tendsto (fun r => ‖(P.map n (discRadiusPoint (ζ : ℂ) (by simp) r) : ℂ)‖)
        radialApproach (𝓝 1) := by
  filter_upwards [hends] with ζ hζ
  obtain ⟨e, he⟩ := hζ
  exact P.radial_norm_one_of_proper_map_and_end n hp ζ e he

/-- Whenever a complex radial limit exists in the preceding construction,
its norm is one. Fatou existence is not asserted by this lemma. -/
theorem PreferredDiscLift.radial_limit_norm_eq_one_of_proper_map_and_end
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (hp : IsProperMap (F.map n)) (ζ : Circle)
    (e : SurfaceEnd (F.U n))
    (he : SurfaceEnd.TendsToEndAlong
      (fun r => (P.cover n).projection (discRadiusPoint (ζ : ℂ) (by simp) r))
      radialApproach e) (w : ℂ)
    (hw : Tendsto
      (fun r => (P.map n (discRadiusPoint (ζ : ℂ) (by simp) r) : ℂ))
      radialApproach (𝓝 w)) : ‖w‖ = 1 := by
  let : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  have : radialApproach.NeBot := by rw [radialApproach_eq_atTop]; infer_instance
  exact tendsto_nhds_unique (continuous_norm.tendsto w |>.comp hw)
    (P.radial_norm_one_of_proper_map_and_end n hp ζ e he)

end MCWDClassification