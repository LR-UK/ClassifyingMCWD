module
public import MCWDClassification.ConformalAnnulusModels

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Two conformal annulus coordinates on one surface determine an actual
biholomorphic map between the two round annuli. This is the comparison
needed for intrinsic modulus; equality of the radii is not assumed here. -/
theorem compare_conformal_round_annulus_models
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (r s : ℝ) (hr : HasConformalRoundAnnulusModel M r)
    (hs : HasConformalRoundAnnulusModel M s) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
      e.target = {w : ℂ | s < ‖w‖ ∧ ‖w‖ < 1} ∧
      DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target := by
  obtain ⟨a, has, hat, ha, hai⟩ := hr
  obtain ⟨b, hbs, hbt, hb, hbi⟩ := hs
  let e := a.symm.trans b
  have hes : e.source = a.target := by
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      hbs, preimage_univ, inter_univ]
  have het : e.target = b.target := by
    simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      has, preimage_univ, inter_univ]
  refine ⟨e, hes.trans hat, het.trans hbt, ?_, ?_⟩
  · intro z hz
    have hza : z ∈ a.target := hes ▸ hz
    have hzb : a.symm z ∈ b.source := by rw [hbs]; trivial
    have hia := (hai z hza).mdifferentiableAt (a.open_target.mem_nhds hza)
    have hfb := (hb _ hzb).mdifferentiableAt (b.open_source.mem_nhds hzb)
    exact (hfb.comp z hia).differentiableAt.differentiableWithinAt
  · intro z hz
    have hzb : z ∈ b.target := het ▸ hz
    have hza : b.symm z ∈ a.source := by rw [has]; trivial
    have hib := (hbi z hzb).mdifferentiableAt (b.open_target.mem_nhds hzb)
    have hfa := (ha _ hza).mdifferentiableAt (a.open_source.mem_nhds hza)
    exact (hfa.comp z hib).differentiableAt.differentiableWithinAt
end MCWDClassification
