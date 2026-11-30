module
public import MCWDClassification.RadialTransverseCornerFrontier
public import MCWDClassification.RegularOpenAxisSide

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- The genuine exterior-approach condition determines the occupied side of
the ORIGINAL analytic coordinate. Restricting only its source preserves its
inverse function, marked parameter t, circle radius R and radial derivative.
The resulting own cut-frontier chart requires NO one-sided-chart assumption. -/
theorem exists_radial_transverse_cut_frontier_axis
    {W : Set ℂ} (hW : IsOpen W) (e : OpenPartialHomeomorph ℂ ℂ)
    (p : ℂ) (t R : ℝ) (hp : p ∈ e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hR : 0 < R) (hpR : p ∈ sphere (0 : ℂ) R)
    (hψ : DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0)
    (hfront : ∀ w ∈ e.source, w ∈ frontier W ↔ (e w).re = 0)
    (hexterior : p ∉ interior (closure W)) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, p ∈ c.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ frontier (W ∩ ball (0 : ℂ) R) ↔ (c w).re = 0 := by
  have hept : e p = (t : ℂ)*Complex.I := by rw [←hpt]; exact e.right_inv ht
  have hre : (e p).re = 0 := by rw [hept]; simp
  obtain ⟨V,hV,hpV,hVs,hside⟩ :=
    exists_one_sided_neighbourhood_of_frontier_axis hW e p hp hre hfront hexterior
  let d := e.restr V
  have hpd : p ∈ d.source := by rw [e.restr_source' V hV]; exact ⟨hp,hpV⟩
  have hdi : AnalyticOnNhd ℂ d.symm d.target := by
    intro w hw
    exact hei w hw.1
  have htd : (t : ℂ)*Complex.I ∈ d.target := by
    rw [←hept]
    exact d.map_source hpd
  have hsideD : (∀ w ∈ d.source, w ∈ W ↔ (d w).re < 0) ∨
      (∀ w ∈ d.source, w ∈ W ↔ 0 < (d w).re) := by
    rcases hside with hleft | hright
    · left
      intro w hw
      rw [e.restr_source' V hV] at hw
      exact hleft w hw.2
    · right
      intro w hw
      rw [e.restr_source' V hV] at hw
      exact hright w hw.2
  exact exists_radial_transverse_cut_frontier_axis_of_one_sided_coordinate
    d p t R hpd hdi htd hpt hR hpR hψ hd hsideD

end MCWDClassification



