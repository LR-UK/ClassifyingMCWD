module
public import MCWDClassification.PositiveWeightedLayerAbsoluteBoundary
public import MCWDClassification.MeromorphicNetworkPieceTraceData
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Canonical positive layers of EVERY SAME native sourcepiece have their
ENTIRE physical frontier on the actual mapped sourcepiece frontier. The
source compact regularity, map, layer support and positivity are derived;
no polygonal target-cell or layer-boundary certificate is assumed. -/
theorem forwardComponent_native_piece_positive_layer_absolute_support
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) (hA : IsClosed A) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ A) (f.representative x)
      ∀ m : ℕ,frontier (Δ ∩ {y | (m+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ⊆
        f.representative '' frontier D := by
  dsimp only
  intro x hx m
  obtain ⟨DO,VO,hDO,hVO,_hDc,_hVc,hDk,hDreg,_hDU,hm⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R A hA x hx
  have hh := MCWDClassification.positive_weighted_layer_absolute_boundary_support DO.isOpen hDk
    (f.analyticOnNhd_regularSet.mono hDreg) (fun p _ => f.not_eventually_const hn p)
    (mapsTo_iff_image_subset.mp hm) (Nat.succ_pos m)
  simpa only [hDO,hVO,Nat.cast_succ] using hh

/-- The SAME positive piece-layers have relative boundary supported on the
ORIGINAL free circular boundary, not on the lifted target-cut banks. The
circle/radius and actual native sourcepiece are unchanged; no layer length
or selected-edge incidence is an input. -/
theorem forwardComponent_native_piece_positive_layer_original_circle_support
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) (hA : IsClosed A) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ A) (f.representative x)
      ∀ m : ℕ,(frontier (Δ ∩ {y | (m+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∩ Δ) ⊆
        f.representative '' ((frontier C ∩ W) ∩ sphere (0 : ℂ) R) := by
  dsimp only
  intro x hx m
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ A) (f.representative x)
  have hreg : closure C ⊆ f.regularSet :=
    (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R).2.1
  have hK : IsClosed K := (f.analyticOnNhd_regularSet.continuousOn.mono hreg).preimage_isClosed_of_isClosed isClosed_closure hA
  obtain ⟨hrelative,hcircle⟩ := f.forwardComponent_radial_network_piece_relative_frontier hn hz n hΩ hΩk hΩV a R A hA hK x hx
  have hs := f.forwardComponent_native_piece_positive_layer_absolute_support hn hz n hΩ hΩk hΩV a R A hA x hx m
  intro y hy
  obtain ⟨p,hp,hpy⟩ := hs hy.1
  have hpRel : p ∈ frontier D ∩ f.representative ⁻¹' Δ := by
    refine ⟨hp,?_⟩
    change f.representative p ∈ Δ
    rw [hpy]
    exact hy.2
  have hpCircle := hcircle hpRel
  rw [hrelative] at hpRel
  exact ⟨p,⟨hpRel.1.2,hpCircle⟩,hpy⟩
end WanderingDynamics.PlaneMeromorphicMap
