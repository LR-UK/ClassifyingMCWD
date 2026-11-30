module
public import MCWDClassification.TransverseArcGermRestriction
public import MCWDClassification.MeromorphicPolygonalCriticalRadii

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual Sard/corner-avoiding chart extends to the FULL actual
preimage frontier by restricting its neighbourhood. The inverse and radial
parameter are retained, so this discharges the full-frontier input needed
at a transverse cutting-circle corner. -/
theorem forwardComponent_transverse_full_frontier_chart
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (P : Set ℂ) (hP : P.Finite) {p : ℂ}
    (hpf : p ∈ frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω))
    (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ)
    (hp : p ∈ e.source) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ w ∈ e.source, w ∈ ((f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' (frontier Ω \ P)) ↔ (e w).re = 0)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hψ : DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ,
      p ∈ q.source ∧ AnalyticOnNhd ℂ q q.source ∧
      AnalyticOnNhd ℂ q.symm q.target ∧
      (∀ w ∈ q.source, w ∈ frontier
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ↔ (q w).re = 0) ∧
      (t : ℂ)*Complex.I ∈ q.target ∧ q.symm ((t : ℂ)*Complex.I) = p ∧
      DifferentiableAt ℝ (fun s : ℝ => dist (q.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ∧
      deriv (fun s : ℝ => dist (q.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  have hFW := f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV
  have hpU : p ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' frontier Ω := hFW ▸ hpf
  have hep : e p = (t : ℂ)*Complex.I := by rw [←hpt];exact e.right_inv ht
  have hpS := (haxis p hp).mpr (by rw [hep];simp)
  have hpP : f.representative p ∉ P := hpS.2.2
  have hcont : ContinuousAt f.representative p :=
    (f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hpU.1) 0).continuousAt
  have hnear : ∀ᶠ w in 𝓝 p, f.representative w ∉ P :=
    hcont.preimage_mem_nhds (hP.isClosed.isOpen_compl.mem_nhds hpP)
  apply MCWDClassification.exists_transverse_arc_chart_of_eventually_eq e t hp he hei haxis ht hpt hψ hd
  filter_upwards [hnear] with w hw
  rw [hFW]
  change (w ∈ (f.forwardComponent z n : Set ℂ) ∧ f.representative w ∈ frontier Ω ∧
    f.representative w ∉ P) ↔ w ∈ (f.forwardComponent z n : Set ℂ) ∧ f.representative w ∈ frontier Ω
  simp only [hw,not_false_eq_true,and_true]

end WanderingDynamics.PlaneMeromorphicMap
