module
public import MCWDClassification.AnalyticArcCriticalRadii

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Restrict the SAME transverse analytic coordinate to a set with the same
germ. Its inverse function and radial parameter are unchanged, so every
nonzero-derivative certificate is retained literally. -/
theorem exists_transverse_arc_chart_of_eventually_eq
    {S T : Set ℂ} {p : ℂ} (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ)
    (hp : p ∈ e.source) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hψ : DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0)
    (hgerm : ∀ᶠ w in 𝓝 p, w ∈ S ↔ w ∈ T) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ,
      p ∈ q.source ∧ AnalyticOnNhd ℂ q q.source ∧
      AnalyticOnNhd ℂ q.symm q.target ∧
      (∀ w ∈ q.source, w ∈ T ↔ (q w).re = 0) ∧
      (t : ℂ)*Complex.I ∈ q.target ∧ q.symm ((t : ℂ)*Complex.I) = p ∧
      DifferentiableAt ℝ (fun s : ℝ => dist (q.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ∧
      deriv (fun s : ℝ => dist (q.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp hgerm
  let q := (OpenPartialHomeomorph.ofSet V hVo).trans e
  refine ⟨q,⟨hpV,hp⟩,?_,?_,?_,?_,hpt,hψ,hd⟩
  · intro w hw
    exact he w hw.2
  · intro w hw
    exact hei w hw.1
  · intro w hw
    exact (hV hw.1).symm.trans (haxis w hw.2)
  · exact ⟨ht,by change e.symm ((t : ℂ)*Complex.I) ∈ V; rw [hpt];exact hpV⟩

end MCWDClassification
