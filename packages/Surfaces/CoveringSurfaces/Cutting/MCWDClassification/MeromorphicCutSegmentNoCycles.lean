module
public import MCWDClassification.NoncriticalSegmentNoJordanCurve
public import MCWDClassification.MeromorphicLiftedCrosscutTopologicalComponents
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- No Jordan subset occurs in the SAME actual compact cut preimage of a
noncritical straight target arc. Target critical-value avoidance gives
noncriticality on the entire carrier, including endpoints. The actual
source closure/regularity is derived; no no-cycle premise is supplied. -/
theorem forwardComponent_cut_straight_arc_no_jordan_subsets
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (a : ℂ) (R : ℝ) (A : Set ℂ) {α β : ℂ} (hαβ : α ≠ β)
    (hAseg : A ⊆ segment ℝ α β)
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
  apply MCWDClassification.not_isJordanCurve_of_noncritical_map_to_segment hαβ
  · intro p hp
    exact f.analyticOnNhd_regularSet p (hreg p (hDK hp))
  · intro p hp he
    exact disjoint_left.mp havoid (hDK hp).2 ⟨p,⟨hKU (hDK hp),he⟩,rfl⟩
  · intro p hp
    exact hAseg (hDK hp).2

end WanderingDynamics.PlaneMeromorphicMap
