module
public import MCWDClassification.ActualWeightedLayerBoundarySupport
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- A POSITIVE weighted layer already lies in the actual image target.
The target intersection therefore does not create an additional boundary. -/
theorem positive_weighted_layer_eq_global {f : ℂ → ℂ} {C Ω : Set ℂ}
    (himage : f '' C ⊆ Ω) {m : ℕ} (hm : 0 < m) :
    Ω ∩ {y : ℂ | (m : ℕ∞) ≤ fibreMultiplicity f C y} =
      {y : ℂ | (m : ℕ∞) ≤ fibreMultiplicity f C y} := by
  apply inter_eq_right.mpr
  intro y hy
  have hmp : (0 : ℕ∞) < (m : ℕ∞) := by exact_mod_cast hm
  have hne : fibreMultiplicity f C y ≠ 0 := ne_of_gt (hmp.trans_le hy)
  obtain ⟨p,hp,hpy⟩ := fibre_nonempty_of_fibreMultiplicity_ne_zero hne
  exact himage ⟨p,hp,hpy⟩

/-- The ENTIRE boundary of a positive canonical layer is supported by the
actual mapped source boundary, including peripheral target-boundary points.
This is the univ specialization of the checked boundary-support theorem. -/
theorem positive_weighted_layer_absolute_boundary_support
    {f : ℂ → ℂ} {C Ω : Set ℂ} (hC : IsOpen C) (hK : IsCompact (closure C))
    (hf : AnalyticOnNhd ℂ f (closure C))
    (hnc : ∀ z ∈ closure C,¬ ∀ᶠ w in 𝓝 z,f w = f z)
    (himage : f '' C ⊆ Ω) {m : ℕ} (hm : 0 < m) :
    frontier (Ω ∩ {y : ℂ | (m : ℕ∞) ≤ fibreMultiplicity f C y}) ⊆ f '' frontier C := by
  rw [positive_weighted_layer_eq_global himage hm]
  simpa only [univ_inter,inter_univ] using
    weighted_layer_frontier_subset_mapped_boundary (Ω := univ) hC hK hf hnc isOpen_univ m
end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- On the SAME actual radial cut, positive levels have absolute physical
boundary support, so original peripheral stars can use the full frontier.
No absolute-support certificate or additional target hypothesis is assumed. -/
theorem forwardComponent_radial_positive_layer_absolute_boundary_support
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (r : ℝ) (m : ℕ) :
    let U := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (U ∩ ball (0 : ℂ) r) a
    frontier (Ω ∩ {y : ℂ | (m+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ⊆
      f.representative '' frontier C := by
  let U := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (U ∩ ball (0 : ℂ) r) a
  change frontier (Ω ∩ {y : ℂ | (m+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ⊆
    f.representative '' frontier C
  have hCo : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  obtain ⟨hK,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a r
  have himage : f.representative '' C ⊆ Ω := by
    rintro y ⟨p,hp,rfl⟩
    exact (connectedComponentIn_subset _ _ hp).1.2
  simpa only [Nat.cast_succ] using
    MCWDClassification.positive_weighted_layer_absolute_boundary_support hCo hK
      (f.analyticOnNhd_regularSet.mono hreg) (fun p _ => f.not_eventually_const hn p) himage (Nat.succ_pos m)
end WanderingDynamics.PlaneMeromorphicMap
