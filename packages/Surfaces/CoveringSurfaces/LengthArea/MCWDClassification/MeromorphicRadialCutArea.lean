module
public import MCWDClassification.MeromorphicCompactTargetClosure
public import MCWDClassification.BolschRadialCutComponents

@[expose] public section
noncomputable section
open Set Metric MeasureTheory

namespace WanderingDynamics.PlaneMeromorphicMap

/-- Every actual marked radial cut above a compact target piece has compact
regular closure and finite spherical area. The full preimage need not be
proper or bounded. -/
theorem forwardComponent_compact_target_radial_cut_area
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) (a : ℂ) (r : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) r) a
    IsCompact (closure C) ∧ closure C ⊆ f.regularSet ∧
      IntegrableOn (fun w => (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w) ^ 2) (closure C) := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) r) a
  have hsub : C ⊆ W ∩ ball (0 : ℂ) r := connectedComponentIn_subset _ _
  have hcl : closure C ⊆ closure W ∩ closedBall (0 : ℂ) r := by
    apply subset_inter (closure_mono (hsub.trans inter_subset_left))
    exact closure_minimal (hsub.trans (inter_subset_right.trans ball_subset_closedBall))
      isClosed_closedBall
  obtain ⟨hK, hKr⟩ :=
    f.forwardComponent_compact_target_bounded_closure_regular hn hz n Ω hΩk hΩV r
  have hc : IsCompact (closure C) := hK.of_isClosed_subset isClosed_closure hcl
  have hr : closure C ⊆ f.regularSet := hcl.trans hKr
  exact ⟨hc, hr, f.integrableOn_sphericalDeriv_sq_compact_regular
    ⟨f.regularSet, f.isOpen_regularSet⟩ Subset.rfl hc hr⟩

/-- The actual finite radial-cut spherical areas form a nonnegative monotone
function. Thus the monotone-area calculus proved for Bolsch applies to the
actual maps once the remaining moving-boundary increment identity is supplied. -/
theorem forwardComponent_compact_target_radial_area_monotone
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) (a : ℂ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let I := fun r => ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) r) a,
      (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w) ^ 2
    (∀ r, 0 ≤ I r) ∧ Monotone I := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := fun r => connectedComponentIn (W ∩ ball (0 : ℂ) r) a
  refine ⟨fun _ => integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  intro r s hrs
  have hi := (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a s).2.2
  have hiC := hi.mono_set (subset_closure : C s ⊆ closure (C s))
  exact setIntegral_mono_set hiC (ae_of_all _ (fun _ => sq_nonneg _))
    (MCWDClassification.bolsch_radial_cut_mono W a 0 hrs).eventuallySubset

end WanderingDynamics.PlaneMeromorphicMap
