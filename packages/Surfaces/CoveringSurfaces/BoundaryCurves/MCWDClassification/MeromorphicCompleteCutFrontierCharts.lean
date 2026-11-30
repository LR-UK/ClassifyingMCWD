module
public import MCWDClassification.MeromorphicTransverseCornerCharts
public import MCWDClassification.MeromorphicJordanPreimageAxisCharts

@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The actual frontier of any component cut off by a finite-radius ball
is compact. This uses only its literal containment in that ball. -/
theorem isCompact_radial_cut_component_frontier (W : Set ℂ) (a : ℂ) (R : ℝ) :
    IsCompact (frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a)) := by
  have hcl : closure (connectedComponentIn (W ∩ ball (0 : ℂ) R) a) ⊆ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans hcl)

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- EVERY point of the actual selected cut frontier now has an ambient
axis chart and a real chart on that exact compact carrier. This includes
both target-polygon corners and transverse cutting-circle corners. All
side/sector data are derived from the actual connected Jordan target.
No Jordan decomposition, graph or manifold chart is assumed as an input. -/
theorem forwardComponent_radial_cut_frontier_complete_charts
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (P : Set ℂ) (hP : P.Finite) (a : ℂ) (R : ℝ) (hR : 0 < R)
    (hdata : ∀ p ∈ frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ sphere (0 : ℂ) R,
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source, w ∈ (f.forwardComponent z n : Set ℂ) ∩
          f.representative ⁻¹' (frontier Ω \ P) ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
        DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0) :
    let C := connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
    IsCompact (frontier C) ∧
      (∀ p ∈ frontier C, ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
        ∀ w ∈ e.source, w ∈ frontier C ↔ (e w).re = 0) ∧
      ∀ p : frontier C, ∃ e : OpenPartialHomeomorph (frontier C) ℝ, p ∈ e.source := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have haxes : ∀ p ∈ frontier C, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source, w ∈ frontier C ↔ (e w).re = 0 := by
    intro p hp
    by_cases hpS : p ∈ sphere (0 : ℂ) R
    · by_cases hpW : p ∈ W
      · obtain ⟨e,hpe,_,_,hzero,haxis⟩ :=
          MCWDClassification.radial_cut_frontier_regular_at_domain_point hW a hR hp hpW
        exact ⟨e,hpe,hzero,haxis⟩
      · have hpclW : p ∈ closure W := closure_mono
          ((connectedComponentIn_subset _ _).trans inter_subset_left) (frontier_subset_closure hp)
        have hpf : p ∈ frontier W := by rw [hW.frontier_eq];exact ⟨hpclW,hpW⟩
        obtain ⟨e,t,hpe,he,hei,haxis,ht,hpt,hψ,hd⟩ := hdata p ⟨hpf,hpS⟩
        exact f.forwardComponent_transverse_circle_cut_frontier_axis_chart
          hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront havoid P hP a p R t hR hp ⟨hpf,hpS⟩
          e hpe he hei haxis ht hpt hψ hd
    · exact f.forwardComponent_radial_cut_frontier_axis_chart_off_circle hn hz n hΩ hΩk hΩV
        s hJ hdis hfront havoid a R hp hpS
  refine ⟨MCWDClassification.isCompact_radial_cut_component_frontier W a R,haxes,?_⟩
  intro p
  obtain ⟨e,hpe,_,haxis⟩ := haxes p p.property
  exact MCWDClassification.real_chart_on_subtype_of_axis_coordinate e (frontier C) p hpe haxis

end WanderingDynamics.PlaneMeromorphicMap
