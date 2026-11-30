module
public import MCWDClassification.RadialTransverseRegularBoundary
public import MCWDClassification.MeromorphicJordanPreimageSides
public import MCWDClassification.TopologicalAxisCoordinateGerms
public import MCWDClassification.MeromorphicFullFrontierTransversality

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- At an ACTUAL transverse circle intersection, the selected component's
OWN frontier has an ambient topological line coordinate. The one-sided domain
property is derived from the connected Jordan target and the noncritical
Fatou restriction; it is not supplied as an extra assumption. The original
analytic chart, parameter t and radial derivative are retained through every
neighbourhood restriction, including the finite-corner-exclusion germ. -/
theorem forwardComponent_transverse_circle_cut_frontier_axis_chart
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (P : Set ℂ) (hP : P.Finite) (a p : ℂ) (R t : ℝ) (hR : 0 < R)
    (hpC : p ∈ frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a))
    (hpCross : p ∈ frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ sphere (0 : ℂ) R)
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : p ∈ e.source)
    (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ w ∈ e.source,
      w ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P) ↔ (e w).re = 0)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hψ : DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, p ∈ c.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ frontier (connectedComponentIn
        (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a) ↔ (c w).re = 0 := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  obtain ⟨d,hpd,_,hdi,haxisD,htD,hptD,hψD,hdD⟩ :=
    f.forwardComponent_transverse_full_frontier_chart hn hz n hΩ hΩk hΩV P hP hpCross.1
      e t hpe he hei haxis ht hpt hψ hd
  have hexterior : p ∉ interior (closure W) :=
    f.forwardComponent_compact_jordan_preimage_frontier_not_interior_closure
      hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront havoid hpCross.1
  obtain ⟨q,hpq,hq0,hqaxis⟩ :=
    MCWDClassification.exists_radial_transverse_cut_frontier_axis
      hW d p t R hpd hdi htD hptD hR hpCross.2 hψD hdD haxisD hexterior
  exact MCWDClassification.exists_axis_coordinate_frontier_connectedComponentIn
    (hW.inter isOpen_ball) a hpC q hpq hq0 hqaxis


/-- The same actual transverse data give the requested real chart on the exact selected component frontier subtype. -/
theorem forwardComponent_transverse_circle_cut_frontier_real_chart
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (P : Set ℂ) (hP : P.Finite) (a p : ℂ) (R t : ℝ) (hR : 0 < R)
    (hpC : p ∈ frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a))
    (hpCross : p ∈ frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ sphere (0 : ℂ) R)
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : p ∈ e.source)
    (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ w ∈ e.source,
      w ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P) ↔ (e w).re = 0)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hψ : DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0) :
    ∃ c : OpenPartialHomeomorph
      (frontier (connectedComponentIn
        (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a)) ℝ,
      (⟨p,hpC⟩ : frontier (connectedComponentIn
        (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a)) ∈ c.source := by
  obtain ⟨c,hpc,_,haxisC⟩ := f.forwardComponent_transverse_circle_cut_frontier_axis_chart
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront havoid P hP a p R t hR hpC hpCross e hpe he hei haxis ht hpt hψ hd
  exact MCWDClassification.real_chart_on_subtype_of_axis_coordinate c _ ⟨p,hpC⟩ hpc haxisC
end WanderingDynamics.PlaneMeromorphicMap


