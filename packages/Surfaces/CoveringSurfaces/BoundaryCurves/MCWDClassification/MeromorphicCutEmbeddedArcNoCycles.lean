module
public import MCWDClassification.NoncriticalEmbeddedArcNoJordanCurve
public import MCWDClassification.MeromorphicLiftedCrosscutTopologicalComponents
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- No Jordan subset occurs in the SAME actual compact cut preimage of a
noncritical embedded target interval, including polygonal arcs. The inverse target parameter is constructed. Target critical-value avoidance gives
noncriticality on the entire carrier, including endpoints. The actual
source closure/regularity is derived; no no-cycle premise is supplied. -/
theorem forwardComponent_cut_embedded_arc_no_jordan_subsets
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (a : ℂ) (R : ℝ) (A : Set ℂ)
    (γ : ℝ → ℂ) (s t : ℝ) (hcγ : ContinuousOn γ (Icc s t))
    (hiγ : InjOn γ (Icc s t)) (hAarc : A ⊆ γ '' Icc s t)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∀ D : Set ℂ,D ⊆ K → ¬ TauCeti.IsJordanCurve D := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  change ∀ D : Set ℂ,D ⊆ K → ¬ TauCeti.IsJordanCurve D
  have hKU : K ⊆ U := by
    intro p hp
    have hpclW : p ∈ closure W := closure_mono
      ((connectedComponentIn_subset _ _).trans inter_subset_left) hp.1
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV] at hpclW
    exact hpclW.1
  have hreg (p : ℂ) (hp : p ∈ K) : p ∈ f.regularSet :=
    f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) (hKU hp)) 0
  intro D hDK
  apply MCWDClassification.not_isJordanCurve_of_noncritical_map_to_embedded_interval γ s t hcγ hiγ
  · intro p hp
    exact f.analyticOnNhd_regularSet p (hreg p (hDK hp))
  · intro p hp he
    exact disjoint_left.mp havoid (hDK hp).2 ⟨p,⟨hKU (hDK hp),he⟩,rfl⟩
  · intro p hp
    exact hAarc (hDK hp).2

end WanderingDynamics.PlaneMeromorphicMap
