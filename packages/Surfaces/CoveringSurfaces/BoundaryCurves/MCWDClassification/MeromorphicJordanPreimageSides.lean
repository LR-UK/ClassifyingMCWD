module
public import MCWDClassification.JordanDomainOpenHalfPlaneCharts
public import MCWDClassification.NoncriticalTopologicalAxisPullbacks
public import MCWDClassification.MeromorphicJordanPreimageAxisCharts

@[expose] public section
noncomputable section
open Set Function
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A connected actual regular target yields an exact one-sided domain
chart at each actual Fatou-preimage frontier point. Connectedness is
available from the constructed target neighbourhood, not a new paper
hypothesis or an assumed conclusion about the cut frontier. -/
theorem forwardComponent_compact_jordan_preimage_domain_halfplane_chart
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    {p : ℂ} (hp : p ∈ frontier
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source, w ∈ ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
        ↔ (e w).re < 0 := by
  have hFW := f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV
  have hpU : p ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' frontier Ω := hFW ▸ hp
  have hd : deriv f.representative p ≠ 0 := by
    intro hd
    exact disjoint_left.mp havoid hpU.2 ⟨p,⟨hpU.1,hd⟩,rfl⟩
  have hreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  obtain ⟨q,hpq,hzero,hside⟩ := MCWDClassification.exists_jordan_domain_open_halfplane_chart
    hΩ hΩc s hJ hdis hfront hpU.2
  have himage : q.IsImage Ω {w : ℂ | w.re < 0} := by
    intro w hw
    exact (hside w hw).symm
  obtain ⟨e,hpe,hze,heimage⟩ := MCWDClassification.exists_set_coordinate_restricted_preimage_noncritical
    (f.forwardComponent z n).isOpen (f.analyticOnNhd_regularSet.mono hreg)
    hpU.1 hd q hpq hzero himage
  exact ⟨e,hpe,hze,fun w hw => (heimage hw).symm⟩

/-- Exterior approach for the actual full Fatou-preimage frontier, as
needed to choose the correct occupied side in an analytic arc chart. -/
theorem forwardComponent_compact_jordan_preimage_frontier_not_interior_closure
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    {p : ℂ} (hp : p ∈ frontier
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) :
    p ∉ interior (closure ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) := by
  obtain ⟨e,hpe,hzero,hside⟩ := f.forwardComponent_compact_jordan_preimage_domain_halfplane_chart
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront havoid hp
  exact MCWDClassification.not_mem_interior_closure_of_open_halfplane_chart e hpe hzero hside

end WanderingDynamics.PlaneMeromorphicMap
