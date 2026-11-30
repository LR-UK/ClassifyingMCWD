module
public import MCWDClassification.HarmonicFactorFromSection
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Restrict a real-valued function to a transverse straight line. -/
theorem hasDerivAt_transverse_restriction
    (u : ℂ → ℝ) (z e : ℂ) (hu : DifferentiableAt ℝ u z) :
    HasDerivAt (fun t : ℝ => u (z + t • e)) (fderiv ℝ u z e) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  simpa [Function.comp_def] using hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

/-- The inverse function theorem along a transverse line supplies a smooth
local section at a regular point. This constructs the section used in the
local factorisation at manuscript line 1135. -/
theorem exists_smooth_section_at_regular_point
    (u : ℂ → ℝ) (z e : ℂ) (hu : ContDiffAt ℝ 2 u z)
    (he : fderiv ℝ u z e ≠ 0) :
    ∃ s : ℝ → ℂ, s (u z) = z ∧ ContDiffAt ℝ 2 s (u z) ∧
      ∀ᶠ t in 𝓝 (u z), u (s t) = t := by
  let l : ℝ → ℂ := fun t => z + t • e
  let f : ℝ → ℝ := u ∘ l
  have hl : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hzero : l 0 = z := by simp [l]
  have hfzero : f 0 = u z := by simp [f, l]
  have hf : ContDiffAt ℝ 2 f 0 := by
    exact (hzero ▸ hu).comp 0 hl.contDiffAt
  have hd : HasDerivAt f (fderiv ℝ u z e) 0 :=
    hasDerivAt_transverse_restriction u z e (hu.differentiableAt (by norm_num))
  have hfd := hd.hasFDerivAt_equiv he
  let g := hf.localInverse hfd (by norm_num)
  have hgzero : g (u z) = 0 := by
    simpa [g, hfzero] using hf.localInverse_apply_image hfd (by norm_num)
  have hg : ContDiffAt ℝ 2 g (u z) := by
    simpa [g, hfzero] using hf.to_localInverse hfd (by norm_num)
  refine ⟨l ∘ g, ?_, hl.contDiffAt.comp (u z) hg, ?_⟩
  · simp [hgzero, hzero]
  · have hr := (hf.hasStrictFDerivAt' hfd (by norm_num)).eventually_right_inverse
    simpa [ContDiffAt.localInverse, g, hfzero, f, Function.comp_def, hzero] using hr

/-- Restrict the section to an open interval, keeping its image in any
prescribed neighbourhood of the regular point. -/
theorem exists_smooth_section_on_interval
    (u : ℂ → ℝ) (z e : ℂ) (hu : ContDiffAt ℝ 2 u z)
    (he : fderiv ℝ u z e ≠ 0) (W : Set ℂ) (hW : W ∈ 𝓝 z) :
    ∃ (s : ℝ → ℂ) (a b : ℝ), u z ∈ Ioo a b ∧ s (u z) = z ∧
      ContDiffOn ℝ 2 s (Ioo a b) ∧ MapsTo s (Ioo a b) W ∧
      ∀ t ∈ Ioo a b, u (s t) = t := by
  obtain ⟨s, hsz, hs, hright⟩ := exists_smooth_section_at_regular_point u z e hu he
  obtain ⟨J, hJ, hsJ⟩ := hs.contDiffOn le_rfl (by norm_num)
  have hmap : ∀ᶠ t in 𝓝 (u z), s t ∈ W := by
    have hW' : W ∈ 𝓝 (s (u z)) := hsz.symm ▸ hW
    exact hs.continuousAt hW'
  obtain ⟨a, b, hzab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hJ (hmap.and hright))
  refine ⟨s, a, b, hzab, hsz, hsJ.mono (fun t ht => (hab ht).1), ?_, ?_⟩
  · intro t ht
    exact (hab ht).2.1
  · intro t ht
    exact (hab ht).2.2

end MCWDClassification
