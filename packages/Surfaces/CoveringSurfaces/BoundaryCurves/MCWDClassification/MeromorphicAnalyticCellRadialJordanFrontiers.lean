module
public import MCWDClassification.MeromorphicCompleteCutFrontierCharts
public import MCWDClassification.MeromorphicFiniteTargetCornerRadii
public import MCWDClassification.ComplexCompactRealChartJordanFamily

@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Actual analytic-arc Sard data on a finite-Jordan target boundary gives
ONE derived null exceptional-radius set for EVERY marked radial component.
The finite target-corner hit radii are derived and removed. All source
frontier axis/subtype charts and finite disjoint Jordan families are outputs;
no source frontier chart or Jordan conclusion is supplied. -/
theorem forwardComponent_analytic_cell_good_radii_jordan_frontiers
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Δ : Set ℂ} (hΔ : IsOpen Δ) (hΔc : IsConnected Δ) (hΔk : IsCompact (closure Δ))
    (hΔV : closure Δ ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Δ = ⋃ C ∈ s,C)
    (havoid : Disjoint (frontier Δ)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (P : Set ℂ) (hP : P.Finite) (N : Set ℝ) (hN : volume N = 0) (h0 : (0 : ℝ) ∈ N)
    (hSard :
      let S := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Δ \ P)
      ∀ R : ℝ,R ∉ N → ∀ v ∈ S,‖v‖ = R →
        ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
          v ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
          (∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0) ∧
          (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = v ∧
          DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ∧
          deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0) :
    ∃ M : Set ℝ,volume M = 0 ∧ (0 : ℝ) ∈ M ∧
      ∀ R : ℝ,0 < R → R ∉ M → ∀ a : ℂ,
        let D := connectedComponentIn
          (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Δ) ∩ ball (0 : ℂ) R) a
        IsCompact (frontier D) ∧
          (∀ v ∈ frontier D,∃ e : OpenPartialHomeomorph ℂ ℂ,v ∈ e.source ∧ e v = 0 ∧
            ∀ w ∈ e.source,w ∈ frontier D ↔ (e w).re = 0) ∧
          (∀ v : frontier D,∃ e : OpenPartialHomeomorph (frontier D) ℝ,v ∈ e.source) ∧
          ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier D ∧
            (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ b,∀ D' ∈ b,C ≠ D' → Disjoint C D') := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Δ
  let B := (fun v : ℂ => dist v 0) '' (closure W ∩ f.representative ⁻¹' P)
  have hB : volume B = 0 := f.forwardComponent_target_corner_radii_null hn hz n Δ hΔk hΔV hP
  refine ⟨N ∪ B,measure_union_null hN hB,Or.inl h0,?_⟩
  intro R hR hRM a
  have hRN : R ∉ N := fun h => hRM (Or.inl h)
  have hFW : frontier W = U ∩ f.representative ⁻¹' frontier Δ :=
    f.forwardComponent_compact_target_preimage_frontier hn hz n Δ hΔ hΔk hΔV
  have hdata : ∀ v ∈ frontier W ∩ sphere (0 : ℂ) R,
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        v ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source,w ∈ U ∩ f.representative ⁻¹' (frontier Δ \ P) ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = v ∧
        DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
    rintro v ⟨hvF,hvR⟩
    have hvnorm : ‖v‖ = R := by simpa only [mem_sphere,dist_zero_right] using hvR
    have hvtarget : v ∈ U ∩ f.representative ⁻¹' frontier Δ := hFW ▸ hvF
    have hvP : f.representative v ∉ P := by
      intro h
      apply hRM
      apply Or.inr
      exact ⟨v,⟨frontier_subset_closure hvF,h⟩,by simpa only [dist_zero_right] using hvnorm⟩
    exact hSard R hRN v ⟨hvtarget.1,⟨hvtarget.2,hvP⟩⟩ hvnorm
  obtain ⟨hK,haxes,hreal⟩ := f.forwardComponent_radial_cut_frontier_complete_charts
    hn hz n hΔ hΔc hΔk hΔV s hJ hdis hfront havoid P hP a R hR hdata
  obtain ⟨b,hcover,hbJ,hbdis⟩ :=
    MCWDClassification.exists_complex_disjoint_jordan_family_of_compact_real_charts _ hK hreal
  exact ⟨hK,haxes,hreal,b,hcover,hbJ,hbdis⟩

end WanderingDynamics.PlaneMeromorphicMap
