module
public import MCWDClassification.MeromorphicAnalyticCellRadialJordanFrontiers
public import MCWDClassification.TransverseArcCircleIsolation
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Full actual cell-preimage frontier/circle intersections are finite
at every radius outside one derived null set. Actual target-corner hits
are removed; compactness plus the existing analytic radial transverse
charts proves finiteness. No polygonal-circle certificate for the cell
or finite intersection conclusion is assumed. -/
theorem forwardComponent_analytic_cell_good_radii_finite_frontier_circle
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Δ : Set ℂ} (hΔ : IsOpen Δ) (hΔk : IsCompact (closure Δ))
    (hΔV : closure Δ ⊆ f.forwardComponent z (n+1))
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
      ∀ R : ℝ,0 < R → R ∉ M →
        (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Δ) ∩
          sphere (0 : ℂ) R).Finite := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Δ
  let B := (fun v : ℂ => dist v 0) '' (closure W ∩ f.representative ⁻¹' P)
  have hB : volume B = 0 := f.forwardComponent_target_corner_radii_null hn hz n Δ hΔk hΔV hP
  refine ⟨N ∪ B,measure_union_null hN hB,Or.inl h0,?_⟩
  intro R hR hRM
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
  apply MCWDClassification.compact_finite_of_radial_transverse_charts
    (S := U ∩ f.representative ⁻¹' (frontier Δ \ P))
    ((isCompact_sphere (0 : ℂ) R).inter_left isClosed_frontier) R inter_subset_right
  intro v hv
  obtain ⟨e,t,he,_ha,_hai,haxis,ht,hpt,hpsi,hd⟩ := hdata v hv
  exact ⟨e,t,he,haxis,ht,hpt,hpsi,hd⟩
end WanderingDynamics.PlaneMeromorphicMap
