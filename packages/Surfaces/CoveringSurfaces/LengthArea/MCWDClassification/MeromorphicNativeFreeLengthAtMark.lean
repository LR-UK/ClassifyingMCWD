module
public import MCWDClassification.MeromorphicNetworkRelativeBoundary
public import MCWDClassification.SourceDualPhysicalMarkCompatibility
public import TauCeti.MeasureTheory.Integral.CircleLIntegral
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The literal native length charge is exactly the SAME physical
sourcepiece's free-circle length over its actual target cell, at EVERY
choice of mark. No target-cell or piece-label compatibility is supplied;
closedness of the actual lifted network and the relative-boundary identity
are derived from the actual compact regular meromorphic cut. -/
theorem forwardComponent_native_free_circle_length_at_mark
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) (hA : IsClosed A) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    let ρ := U.indicator (fun w => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) w))
    ∀ x (hx : x ∈ C \ K),
      let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ A) (f.representative x)
      (Subtype.val : C → ℂ) '' S = D ∧
        TauCeti.circleLIntegral
          (((frontier ((Subtype.val : C → ℂ) '' S) ∩ (frontier C ∩ W)) \ K).indicator ρ) 0 R =
        TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator ρ) 0 R := by
  dsimp only
  intro x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' A
  obtain ⟨_hCk,hCreg,_harea⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hK : IsClosed K := ((f.analyticOnNhd_regularSet.mono hCreg).continuousOn).preimage_isClosed_of_isClosed isClosed_closure hA
  have hpre : (Subtype.val : C → ℂ) ⁻¹' (C \ K) = ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ := by
    ext y
    exact and_iff_right y.property
  have himage := MCWDClassification.image_subtype_connectedComponentIn (show C \ K ⊆ C from sdiff_subset) hx
  rw [hpre] at himage
  have hrel := f.forwardComponent_radial_network_piece_relative_frontier hn hz n hΩ hΩk hΩV a R A hA hK x hx
  refine ⟨himage,?_⟩
  rw [himage,hrel.1]
end WanderingDynamics.PlaneMeromorphicMap
